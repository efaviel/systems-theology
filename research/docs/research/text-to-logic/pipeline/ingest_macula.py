"""Convert MACULA lowfat syntax trees into plain rows for the TextLogic system.

This step changes file format only. It makes no linguistic decision: every row
is one node of a MACULA tree, in document order, with its nesting depth and a
fixed list of its attributes copied from the source.

Mechanical normalizations (all of them):
  * `xml:id` is written as `id`, and the leading letter of every id (`n` in the
    Greek files, `o` in the Hebrew files) is removed, so that ids and the
    pointers to them (`frame`, `subjref`, `referent`, `participantref`) agree.
  * `Rule` is written as `rule` (the Greek files use both spellings).
  * Multi-valued pointer attributes are written as repeated keys:
    `frame="A0:n1 A1:n2;n3"` becomes `A0=1`, `A1=2`, `A1=3`;
    `referent="n1 n2"` becomes `referent=1`, `referent=2`.
  * Runs of whitespace inside a value become one space.
  * Attributes outside the allowlists below are dropped. The dropped ones
    include the United Bible Societies word-meaning fields (`ln`, `domain`,
    `sdbh`, `lexdomain`, `coredomain`), which MACULA uses by permission.
    `corpus --with-ubs-senses` copies them into the local row files, for
    analysis on this machine; they are never written into a Lean data module
    and the row files are not committed.

Row file format (`.tlr`, UTF-8, tab separated):
    depth <TAB> kind <TAB> text <TAB> key=value <TAB> key=value ...
where kind is `s` (sentence), `g` (word group) or `w` (word or morph).

Usage:
    python ingest_macula.py corpus  --cache <treebank_cache> --out <corpus_dir>
    python ingest_macula.py passage --cache <treebank_cache> --lang grc \
        --ref "1CO 15:12-20" --module FirstCorinthians15 --out <file.lean>

Sources: MACULA Greek Linguistic Datasets and MACULA Hebrew Linguistic
Datasets (Clear Bible / Biblica, CC BY 4.0), github.com/Clear-Bible.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

XML_ID = "{http://www.w3.org/XML/1998/namespace}id"
FORMAT_VERSION = 1

GREEK_WORD = ["ref", "class", "type", "lemma", "normalized", "morph", "person", "number",
              "gender", "case", "tense", "voice", "mood", "degree", "role", "gloss", "after",
              "discontinuous", "junction", "rule"]
GREEK_GROUP = ["class", "rule", "role", "type", "articular", "clauseType", "junction",
               "predication"]
HEBREW_WORD = ["ref", "class", "pos", "type", "lemma", "morph", "stem", "person", "gender",
               "number", "state", "lang", "role", "english", "after", "greek",
               "transliteration", "sensenumber"]
HEBREW_GROUP = ["class", "rule", "role", "head", "clausetype", "articular"]
POINTERS = ["subjref", "referent", "participantref"]
# Word meaning as the United Bible Societies dictionaries code it: for Greek
# the Louw-Nida entry (`ln`, chapter and number) and its domain and subdomain
# (`domain`, six digits); for Hebrew the entry and sense in the Semantic
# Dictionary of Biblical Hebrew (`sdbh`), its lexical domains (`lexdomain`)
# and its core domain (`coredomain`). The codes themselves are not written
# into this repository.
UBS_SENSES = {"grc": ["ln", "domain"], "hbo": ["sdbh", "lexdomain", "coredomain"]}

LANGS = {
    "grc": {"repo": "macula-greek", "dir": "SBLGNT/lowfat", "word": GREEK_WORD,
            "group": GREEK_GROUP},
    "hbo": {"repo": "macula-hebrew", "dir": "WLC/lowfat", "word": HEBREW_WORD,
            "group": HEBREW_GROUP},
}

WS = re.compile(r"\s+")


def clean(value: str) -> str:
    return WS.sub(" ", value).strip()


def strip_id(value: str) -> str:
    value = value.strip().rstrip(";")
    return value[1:] if value[:1].isalpha() else value


def local(tag: str) -> str:
    return tag.split("}")[-1]


def word_attrs(el: ET.Element, allow: list[str], extra: list[str]) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    if el.get(XML_ID):
        out.append(("id", strip_id(el.get(XML_ID))))
    for key in allow + extra:
        value = el.get(key)
        if value is not None and clean(value) != "":
            out.append((key, clean(value)))
    frame = el.get("frame")
    if frame:
        for part in clean(frame).split(" "):
            if ":" not in part:
                continue
            label, targets = part.split(":", 1)
            for target in targets.split(";"):
                if target.strip():
                    out.append((label, strip_id(target)))
    for key in POINTERS:
        value = el.get(key)
        if value:
            for target in clean(value).split(" "):
                if target.strip():
                    out.append((key, strip_id(target)))
    return out


def group_attrs(el: ET.Element, allow: list[str]) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    for key in allow:
        value = el.get(key)
        if key == "rule" and value is None:
            value = el.get("Rule")
        if value is not None and clean(value) != "":
            out.append((key, clean(value)))
    return out


def sentence_rows(sent: ET.Element, spec: dict, index: int, extra: list[str]):
    """Yield (depth, kind, text, attrs) for one sentence."""
    refs = [m.get("id") for m in sent.iter() if local(m.tag) == "milestone" and m.get("id")]
    if not refs and sent.get("id"):
        refs = [sent.get("id")]
    attrs = [("n", str(index))] + [("ref", r) for r in refs]
    yield 0, "s", "", attrs

    def walk(el: ET.Element, depth: int):
        tag = local(el.tag)
        if tag == "w":
            yield depth, "w", clean(el.text or ""), word_attrs(el, spec["word"], extra)
        elif tag in ("wg", "c"):
            attrs_g = group_attrs(el, spec["group"])
            if tag == "c":
                attrs_g = [("class", "compound")] + attrs_g
            yield depth, "g", "", attrs_g
            for child in el:
                yield from walk(child, depth + 1)

    for child in sent:
        if local(child.tag) in ("w", "wg", "c"):
            yield from walk(child, 1)


def source_files(cache: pathlib.Path, lang: str) -> dict[str, list[pathlib.Path]]:
    """Map an output book name to its source files, in order."""
    spec = LANGS[lang]
    folder = cache / spec["repo"] / pathlib.Path(spec["dir"])
    books: dict[str, list[pathlib.Path]] = {}
    for path in sorted(folder.glob("*.xml")):
        name = path.stem
        if lang == "grc":
            if not re.match(r"^\d\d-", name):
                continue
            books.setdefault(name, []).append(path)
        else:
            m = re.match(r"^(\d\d-[A-Za-z0-9]+)-\d+-lowfat$", name)
            if m:
                books.setdefault(m.group(1), []).append(path)
    return books


def commit_of(cache: pathlib.Path, lang: str) -> str:
    repo = cache / LANGS[lang]["repo"]
    if not (repo / ".git").exists():
        marker = repo / "SOURCE.txt"
        if marker.is_file():
            match = re.fullmatch(r"github.com/Clear-Bible/[a-z-]+ commit ([0-9a-f]{40})",
                                 marker.read_text("utf-8").strip())
            if match:
                return match[1]
        return "unknown"
    try:
        return subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
                              capture_output=True, text=True).stdout.strip()
    except Exception:
        return "unknown"


def book_sentences(paths: list[pathlib.Path]):
    for path in paths:
        root = ET.parse(path).getroot()
        for sent in root.iter():
            if local(sent.tag) == "sentence":
                yield sent


def format_row(depth: int, kind: str, text: str, attrs: list[tuple[str, str]]) -> str:
    return "\t".join([str(depth), kind, text] + [f"{k}={v}" for k, v in attrs])


def cmd_corpus(args) -> None:
    cache = pathlib.Path(args.cache)
    out = pathlib.Path(args.out)
    manifest = {"format": FORMAT_VERSION, "languages": {}}
    for lang, spec in LANGS.items():
        extra = (["gloss"] if (lang == "hbo" and args.with_sil_gloss) else []) + \
            (UBS_SENSES[lang] if args.with_ubs_senses else [])
        commit = commit_of(cache, lang)
        (out / lang).mkdir(parents=True, exist_ok=True)
        entry = {"source": f"https://github.com/Clear-Bible/{spec['repo']}", "commit": commit,
                 "tree": spec["dir"], "word_attributes": spec["word"] + extra,
                 "group_attributes": spec["group"], "pointer_attributes": POINTERS,
                 "books": {}}
        for book, paths in source_files(cache, lang).items():
            counts = {"s": 0, "g": 0, "w": 0}
            digest = hashlib.sha256()
            target = out / lang / f"{book}.tlr"
            with open(target, "w", encoding="utf-8", newline="\n") as fh:
                header = f"#tlr {FORMAT_VERSION}\t{lang}\t{spec['repo']}@{commit}\t{book}\n"
                fh.write(header)
                digest.update(header.encode("utf-8"))
                for index, sent in enumerate(book_sentences(paths)):
                    for depth, kind, text, attrs in sentence_rows(sent, spec, index, extra):
                        counts[kind] += 1
                        line = format_row(depth, kind, text, attrs) + "\n"
                        fh.write(line)
                        digest.update(line.encode("utf-8"))
            entry["books"][book] = {"sentences": counts["s"], "groups": counts["g"],
                                    "words": counts["w"], "sha256": digest.hexdigest()}
        entry["totals"] = {k: sum(b[k] for b in entry["books"].values())
                           for k in ("sentences", "groups", "words")}
        manifest["languages"][lang] = entry
        print(lang, commit[:10], entry["totals"])
    with open(out / "manifest.json", "w", encoding="utf-8", newline="\n") as fh:
        json.dump(manifest, fh, ensure_ascii=False, indent=1)
        fh.write("\n")


REF_RE = re.compile(r"^([0-9A-Z]{3}) (\d+):(\d+)(?:-(\d+))?$")


def lean_string(value: str) -> str:
    return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_row(depth: int, kind: str, text: str, attrs: list[tuple[str, str]]) -> str:
    pairs = ", ".join(f"({lean_string(k)}, {lean_string(v)})" for k, v in attrs)
    return f"⟨{depth}, {lean_string(kind)}, {lean_string(text)}, [{pairs}]⟩"


def cmd_passage(args) -> None:
    cache = pathlib.Path(args.cache)
    lang = args.lang
    spec = LANGS[lang]
    m = REF_RE.match(args.ref)
    if not m:
        sys.exit(f"cannot read reference {args.ref!r}; expected e.g. '1CO 15:12-20'")
    book_code, chapter, first, last = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    last = int(last) if last else first
    wanted = {f"{book_code} {chapter}:{v}" for v in range(first, last + 1)}
    commit = commit_of(cache, lang)
    chunks: list[list[str]] = []
    source_name = ""
    for book, paths in source_files(cache, lang).items():
        for index, sent in enumerate(book_sentences(paths)):
            rows = list(sentence_rows(sent, spec, index, []))
            refs = {v for k, v in rows[0][3] if k == "ref"}
            word_refs = {v.split("!")[0] for r in rows for k, v in r[3] if k == "ref" and "!" in v}
            if (refs | word_refs) & wanted:
                chunks.append([lean_row(*r) for r in rows])
                source_name = book
    if not chunks:
        sys.exit(f"no sentence found for {args.ref}")
    lines = [
        "import TextLogic.Source",
        "",
        "/-!",
        f"Generated by `pipeline/ingest_macula.py passage`. Do not edit by hand.",
        "",
        f"Passage: {args.ref}. Every sentence that overlaps the passage is included whole.",
        f"Source: {spec['repo']} at commit {commit}, `{spec['dir']}`, book file `{source_name}`.",
        "MACULA Linguistic Datasets, Clear Bible / Biblica, CC BY 4.0,",
        f"available at https://github.com/Clear-Bible/{spec['repo']}/.",
        "-/",
        "",
        f"namespace TextLogic.Data.{args.module}",
        "",
        f"def source : String := {lean_string(spec['repo'] + '@' + commit)}",
        f"def passage : String := {lean_string(args.ref)}",
        f"def language : String := {lean_string(lang)}",
        "",
    ]
    for i, chunk in enumerate(chunks):
        lines.append(f"def sentence{i} : List RawNode :=")
        lines.append("  [ " + "\n  , ".join(chunk) + " ]")
        lines.append("")
    names = " ++ ".join(f"sentence{i}" for i in range(len(chunks)))
    lines.append(f"def rows : List RawNode := {names}")
    lines.append("")
    lines.append(f"end TextLogic.Data.{args.module}")
    target = pathlib.Path(args.out)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    total = sum(len(c) for c in chunks)
    print(f"{args.ref}: {len(chunks)} sentence(s), {total} rows -> {target}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    c = sub.add_parser("corpus", help="write row files for every book")
    c.add_argument("--cache", required=True)
    c.add_argument("--out", required=True)
    c.add_argument("--with-sil-gloss", action="store_true",
                   help="also copy the Hebrew `gloss` attribute (kept out of committed data)")
    c.add_argument("--with-ubs-senses", action="store_true",
                   help="also copy the word-meaning codes of the United Bible Societies "
                        "dictionaries (kept out of committed data)")
    c.set_defaults(func=cmd_corpus)
    p = sub.add_parser("passage", help="write one passage as a Lean data module")
    p.add_argument("--cache", required=True)
    p.add_argument("--lang", required=True, choices=sorted(LANGS))
    p.add_argument("--ref", required=True)
    p.add_argument("--module", required=True)
    p.add_argument("--out", required=True)
    p.set_defaults(func=cmd_passage)
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
