"""Inventory the source tree and locate shared mathematical inputs in compiled types.

Use from the research directory after proofs.py build. No names are promoted to
kernel conclusions. A type intersection is a reading suggestion, not an edge
of the proof graph.
"""
from collections import defaultdict, Counter, deque
from itertools import combinations
import argparse
import csv
import json
import re
import subprocess

if __package__:
    from . import proofs, library
else:
    import proofs, library

OUT = proofs.OUT
KEYS = ("Aseity", "GroundOrder", "GroundingConnected", "GroundingLocalJoin", "Explains",
        "NecessarySource", "CrossWorldGroundCompleteness", "OmnipotenceScope", "GroundLaws")
HEADER = re.compile(r"\b(?:lemma|theorem)\s+([^\s(:{]+)")


def inventory():
    raw = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others",
                                   "--exclude-standard", "--", "*.lean"], cwd=proofs.ROOT)
    for name in sorted(set(raw.decode().strip("\0").split("\0"))):
        path = proofs.ROOT / name
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8-sig")
        yield name, text, list(library.imports(text))


def write(name, labels, data):
    with (OUT / (name + ".csv")).open("w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(labels)
        w.writerows(data)


def walk(roots, uses):
    route = {x: [x] for x in roots}
    q = deque(sorted(roots))
    while q:
        target = q.popleft()
        for user in sorted(uses.get(target, ())):
            if user not in route:
                route[user] = [user, *route[target]]
                q.append(user)
    return route


def family(module):
    parts = module.split(".")
    return ".".join(parts[:3] if parts[1:2] == ["UnifiedReality"] else parts[:2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", default="Aseity", help="Short or fully qualified Lean name")
    parser.add_argument("--limit", type=int, default=10)
    args = parser.parse_args()
    db = proofs.connect()
    names, paths, locations, kinds, modules = {}, {}, {}, {}, {}
    perfile = defaultdict(list)
    for i, name, mod, kind, line in db.execute("SELECT id,name,module,kind,first FROM decl ORDER BY name"):
        names[i], modules[i], kinds[i] = name, mod, kind
        path = "formal/ddf-lean/" + mod.replace(".", "/") + ".lean"
        paths[i], locations[i] = path, line
        perfile[path].append(i)
    files, written = [], set()
    for path, text, header in inventory():
        ids = perfile.get(path, [])
        lines = text.splitlines()
        found = set()
        for i in ids:
            first = locations[i]
            if first and kinds[i] == "theorem" and not names[i].startswith("_private."):
                match = HEADER.search(lines[first-1])
                if match and names[i].endswith("." + match[1].split(".")[-1]):
                    found.add(i)
        written.update(found)
        files.append((path,len(lines),len(ids),len(found)," | ".join(header),
                      " | ".join(k for k in KEYS if k in text)))
    write("lean-files", ["path","lines","compiled names","located public theorem headers","imports","text hits"], files)
    uses, shared, evidence = defaultdict(set), defaultdict(set), defaultdict(set)
    body, direct, user_types = defaultdict(set),set(),defaultdict(set)
    for x, y, kind in db.execute("SELECT src,dst,context FROM reference"):
        uses[y].add(x)
        if kind == "term" and kinds[x] == kinds[y] == "theorem":
            body[y].add(x)
        if modules[x] != modules[y]:
            direct.add(tuple(sorted((modules[x], modules[y]))))
        if x in written and kind == "type" and kinds[y] in ("definition","inductive") and locations[y]:
            shared[y].add(modules[x])
            evidence[y,modules[x]].add(x)
            user_types[x].add(y)
    anchors = [i for i, n in names.items() if n == args.focus or n.endswith("." + args.focus)]
    if not anchors:
        raise ValueError("No such declaration")
    route = walk(anchors, uses)
    reg = {i:code for i,code in db.execute("SELECT id,code FROM registered")}
    # Traverse from registered theorem through its proof back to prerequisites.
    prereqs = defaultdict(set)
    for target, users in body.items():
        for user in users:
            prereqs[user].add(target)
    spine = walk(reg.keys(), prereqs)
    write("lean-theorems", ["theorem","file","line","registered","type inputs","direct theorem users",
          "registered proof reaching it","route to "+args.focus],
          ((names[i], paths[i], locations[i], reg.get(i,"")," | ".join(sorted(names[j] for j in user_types[i])),
            len(body[i]), reg[spine[i][-1]] if i in spine else "",
            " > ".join(names[j] for j in route.get(i,()))) for i in sorted(written,key=names.get)))
    pairs = defaultdict(set)
    for y, group in shared.items():
        if 2 <= len(group) <= 40:
            for a, b in combinations(sorted(group), 2):
                if (a,b) not in direct and family(a) != family(b):
                    pairs[a,b].add(y)
    def suggestions():
        for (a,b), ys in sorted(pairs.items()):
            score = sum(1/(len(shared[y])-1) for y in sorted(ys))
            def example(m):
                hits = Counter(x for y in sorted(ys) for x in sorted(evidence[y,m]))
                return min(hits, key=lambda x: (x not in route,-hits[x],names[x]))
            x,z = example(a),example(b)
            yield (round(score,6),a,b," | ".join(sorted(names[y] for y in ys)),
                   names[x],locations[x],names[z],locations[z],
                   " | ".join(names[i] for i in (x,z) if i in route))
    results = sorted(suggestions(),key=lambda r:(-r[0],r[1],r[2]))
    write("lean-connections", ["score","module A","module B","shared statement constants across modules",
           "example A","line A","example B","line B","examples with routes to "+args.focus], results)
    paths_in_focus = {modules[i] for i in written if i in route}
    focus_pairs = [r for r in results if r[-1]]
    summary = dict(files=len(files), compiledFiles=len(perfile), distinct=len(names), locatedPublic=len(written),
                   inRegisteredProof=len(written & spine.keys()), suggestedPairs=len(results), focus=args.focus,
                   seeds=[names[x] for x in anchors], focusTheorems=len(written & route.keys()),
                   focusModules=len(paths_in_focus), focusPairs=len(focus_pairs))
    print(json.dumps(summary, ensure_ascii=False))
    for _,a,b,ys,*_ in focus_pairs[:args.limit]:
        print(a.split(".")[-1],b.split(".")[-1],"via",", ".join(y.split(".")[-1] for y in ys.split(" | ")[:6]))
    db.close()


if __name__ == "__main__":
    main()
