"""Index Lean's owned declarations, source ranges and immediate expression references.

Use 'build' from the research directory with the project's pinned native Lake.
Queries use the standard library and a read-only SQLite connection.
"""
from __future__ import annotations

import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "formal/ddf-lean"
OUT = ROOT / "build/research"
DUMP = OUT / "decls.jsonl"
DB = OUT / "proofs.sqlite"
KERNEL = ROOT / "kernel/conclusions.json"


def digest():
    h = sha256()
    for path in [KERNEL, LEAN / "lean-toolchain", LEAN / "DDF.lean",
                 *sorted((LEAN / "DDF").rglob("*.lean"))]:
        h.update(path.relative_to(ROOT).as_posix().encode())
        h.update(sha256(path.read_bytes()).digest())
    return h.hexdigest()


def extract():
    OUT.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "TMP": str(OUT), "TEMP": str(OUT)}
    env.setdefault("LEAN_NUM_THREADS", "4")
    for command in [["build", "DDF.Audit"], ["env", "lean", "../../tools/research/decls.lean"]]:
        subprocess.run(["lake", "--no-cache", *command], cwd=LEAN, check=True, env=env)


def index_file(file=DUMP, output=DB):
    with file.open(encoding="utf-8") as stream:
        rows = [json.loads(line) for line in stream]
    # Lean records some generated equations in several module inventories.
    # A name denotes one constant in the final environment. Keep the complete
    # occurrence ledger and collapse only identical declaration payloads.
    kernel = json.loads(KERNEL.read_text(encoding="utf-8"))
    ids = {row[1]: i for i, row in enumerate(rows)}
    for row in rows:
        if row[2:] != rows[ids[row[1]]][2:]:
            raise ValueError(f"Inconsistent duplicate declaration {row[1]}")
    for row in rows:
        if any(type(j) is not int or j < 0 or j >= len(rows) for group in row[5:] for j in group):
            raise ValueError(f"Invalid reference in {row[1]}")
    paths = {r[0]: (LEAN / (r[0].replace(".", "/") + ".lean")) for r in rows}
    for path in paths.values():
        if not path.is_relative_to(LEAN) or not path.is_file():
            raise ValueError(f"Missing source {path}")
    with sqlite3.connect(output) as db:
        db.executescript("""
            PRAGMA foreign_keys=ON;
            BEGIN;
            DROP TABLE IF EXISTS reference;
            DROP TABLE IF EXISTS registered;
            DROP TABLE IF EXISTS occurrence;
            DROP TABLE IF EXISTS decl;
            DROP TABLE IF EXISTS snapshot;
            CREATE TABLE snapshot(digest TEXT);
            CREATE TABLE decl(id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE, kind TEXT,
                             module TEXT, first INTEGER, last INTEGER);
            CREATE TABLE reference(src INTEGER REFERENCES decl, dst INTEGER REFERENCES decl,
                                   context TEXT CHECK(context IN ('type','term')),
                                   PRIMARY KEY(src,dst)) WITHOUT ROWID;
            CREATE TABLE registered(code TEXT PRIMARY KEY, id INTEGER REFERENCES decl);
            CREATE TABLE occurrence(seq INTEGER PRIMARY KEY, module TEXT, id INTEGER REFERENCES decl);
        """)
        db.execute("INSERT INTO snapshot VALUES(?)", (digest(),))
        db.executemany("INSERT INTO decl VALUES(?,?,?,?,?,?)",
                       ((i, name, kind, mod, start, end)
                        for i, (mod, name, kind, start, end, _, _) in enumerate(rows) if ids[name] == i))
        db.executemany("INSERT INTO occurrence VALUES(?,?,?)",
                       ((i, row[0], ids[row[1]]) for i, row in enumerate(rows)))
        db.executemany("INSERT INTO reference VALUES(?,?,?)",
                       ((i, ids[rows[ref][1]], context) for i, row in enumerate(rows) if ids[row[1]] == i
                        for context, refs in zip(("type", "term"), row[5:], strict=True)
                        for ref in sorted(set(refs))))
        for c in kernel["conclusions"]:
            key = c["leanDeclaration"]
            found = db.execute("SELECT id,module,kind FROM decl WHERE name=?", (key,)).fetchone()
            if not found or found[1:] != (c["moduleName"], "theorem"):
                raise ValueError(f"Registration mismatch for {key}")
            db.execute("INSERT INTO registered VALUES(?,?)", (c["id"], found[0]))
        for t in kernel["oneRealityArchitecture"]["constraintTransfers"]:
            for key in ("sourceLawName", "targetConsequenceName"):
                if not db.execute("SELECT 1 FROM decl WHERE name=?", (t[key],)).fetchone():
                    raise ValueError(f"Missing transfer declaration {t[key]}")
        db.execute("CREATE INDEX by_use ON reference(dst,src)")
        db.execute("CREATE INDEX by_module ON decl(module)")
        stats(db)
    db.close()


def stats(db):
    print("Module inventory entries, theorem entries")
    print(*db.execute("SELECT count(*),sum(kind='theorem') FROM occurrence JOIN decl USING(id)").fetchone())
    print("Distinct names, theorem names, rows with locations, direct references, registered results")
    print(*db.execute("""SELECT count(*),sum(kind='theorem'),sum(first>0),
                          (SELECT count(*) FROM reference),(SELECT count(*) FROM registered)
                          FROM decl""").fetchone())


def connect():
    if not DB.is_file():
        raise ValueError("Run proofs.py build before querying")
    db = sqlite3.connect(DB.as_uri() + "?mode=ro", uri=True)
    if db.execute("SELECT digest FROM snapshot").fetchone() != (digest(),):
        db.close()
        raise ValueError("Sources changed since extraction. Run proofs.py build")
    return db


def check_locations(db):
    if __package__:
        from .library import collect
    else:
        from library import collect
    graph, _ = collect()
    graph.check()
    verified = set()
    for src, kind, module, name in graph.edges:
        if kind not in ("declared_in", "formal_witness"):
            continue
        node = graph.nodes[src]
        expected = db.execute("SELECT module,first FROM decl WHERE name=?", (name,)).fetchone()
        path, line = node["path"].rsplit("#L", 1)
        if expected != (module, int(line)) or graph.nodes[module]["path"] != path:
            raise ValueError(f"Location mismatch for {name} at {node['path']}. Lean gave {expected}")
        verified.add(name)
    print(f"Checked {len(verified):,} distinct declaration links against the compiled environment.")


def resolve(db, key):
    row = db.execute("SELECT id FROM registered WHERE code=?", (key,)).fetchone()
    if row:
        return row[0]
    row = db.execute("SELECT id FROM decl WHERE name=?", (key,)).fetchone()
    if row:
        return row[0]
    found = db.execute("SELECT id FROM decl WHERE substr(name,-length(?)-1)='.'||? LIMIT 2",
                       (key, key)).fetchall()
    if len(found) != 1:
        raise ValueError(f"Expected a unique declaration for {key}. Try search")
    return found[0][0]


def neighbors(db, key, reverse=False):
    src, dst = ("dst", "src") if reverse else ("src", "dst")
    return db.execute(f"SELECT {dst},context FROM reference WHERE {src}=? ORDER BY {dst}", (key,))


def shortest(db, start, end):
    prev, todo = {start: None}, deque([start])
    while todo:
        cur = todo.popleft()
        if cur == end:
            steps = []
            while cur != start:
                source, relation = prev[cur]
                steps.append((relation, cur))
                cur = source
            return [("start", start), *reversed(steps)]
        for key, kind in neighbors(db, cur):
            if key not in prev:
                prev[key] = cur, kind
                todo.append(key)
    return []


def show(db, key, label="", source=False):
    name, kind, mod, first, last = db.execute(
        "SELECT name,kind,module,first,last FROM decl WHERE id=?", (key,)).fetchone()
    path = LEAN / (mod.replace(".", "/") + ".lean")
    suffix = f"#L{first}" if first else ""
    print(label, kind, name, path.relative_to(ROOT).as_posix() + suffix)
    if source and first:
        print("\n".join(path.read_text(encoding="utf-8-sig").splitlines()[first-1:last]))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("build", "check", "search", "show", "uses", "depends", "path"):
        p = sub.add_parser(name)
        if name not in ("build", "check"):
            p.add_argument("key")
        if name == "path":
            p.add_argument("end")
        if name == "search":
            p.add_argument("--kind")
        if name in ("search", "uses", "depends"):
            p.add_argument("--limit", type=int, default=30)
    args = parser.parse_args()
    if args.action == "build":
        extract()
        index_file()
        return
    db = connect()
    if args.action == "check":
        if db.execute("PRAGMA foreign_key_check").fetchone():
            raise ValueError("Invalid reference")
        stats(db)
        check_locations(db)
    elif args.action == "search":
        result = db.execute("""SELECT id FROM decl WHERE instr(lower(name),lower(?)) AND
                            (? IS NULL OR kind=?) ORDER BY first=0, length(name),name LIMIT ?""",
                            (args.key, args.kind, args.kind, args.limit))
        for (key,) in result:
            show(db, key)
    else:
        key = resolve(db, args.key)
        if args.action == "show":
            show(db, key, source=True)
        elif args.action == "path":
            result = shortest(db, key, resolve(db, args.end))
            if not result:
                raise ValueError("No directed reference path")
            for label, node in result:
                show(db, node, label)
        else:
            rows = list(neighbors(db, key, args.action == "uses"))
            for node, label in rows[:args.limit]:
                show(db, node, label)
            print(f"{len(rows)} immediate references")
    db.close()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, sqlite3.Error, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
