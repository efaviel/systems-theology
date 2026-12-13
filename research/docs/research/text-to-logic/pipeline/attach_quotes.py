"""Attach outside quotation data to the corpus rows.

Where a quotation begins and ends, and who speaks, is not something the
grammar-to-logic rules should decide by themselves: Hebrew has no closing
mark, and a wrong guess puts words in the wrong mouth. This step takes that
information from Clear Bible's MACULA Quotation and Speaker Data and writes
it onto every word row of the corpus:

    qd=<n>     level of quotation: 1 the narrator, 2 a saying, 3 a saying
               inside a saying, and so on
    qs=<name>  the speaker the source assigns to the stretch, when it has one.
               The source names the speaker of a stretch as a whole, so the
               name is written only on the words that stand at the level of
               the stretch itself, not on a saying quoted inside it.

The source marks a word 0 when the translations it was built from have no
word aligned to it (object markers, articles, prefixed prepositions). Such a
word takes the level of the next word of its sentence that has one, else of
the word before. A nonlexical Hebrew ending (class x) belongs to its stem
even if the projection assigns the ending a different level. A sentence with
no marked word gets no `qd`, and the rules fall back on grammar there.

The step is its own layer with its own provenance: it rewrites the `.tlr`
files in place, and can be run again (it removes earlier `qd` and `qs` first).

Usage:
    python -I pipeline/attach_quotes.py --corpus corpus --quotes <dir>

`<dir>` holds `alignment-quotations-clear.tsv`, `Clear-Aligned-Projections.tsv`
and `SOURCE.txt` (repository and commit) from
https://github.com/Clear-Bible/speaker-quotations (CC BY 4.0).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys

ALIGN = "alignment-quotations-clear.tsv"
PROJ = "Clear-Aligned-Projections.tsv"
ATTRIBUTION = ("MACULA Quotation and Speaker Data, (c) 2023 by Clear Bible, Inc, "
               "available at https://github.com/Clear-Bible/speaker-quotations/ (CC BY 4.0)")


def word_key(clear_id: str) -> str:
    """The id as the corpus writes it: without the testament letter."""
    return clear_id[1:] if clear_id[:1] in ("o", "n") else clear_id


def load_alignment(path: pathlib.Path):
    """Level of each word, and the words in text order."""
    depth: dict[str, int] = {}
    order: dict[str, int] = {}
    with path.open(encoding="utf-8-sig") as fh:
        next(fh)
        for line in fh:
            cols = line.rstrip("\r\n").split("\t")
            if len(cols) < 5 or not cols[0].strip().isdigit():
                continue
            key = word_key(cols[2].strip())
            # The Greek alignment also contains "n" and "nNOCLEARID".
            # They are unmatched words. Reassigning their positions would
            # move subsequent speaker spans while leaving quote depths intact.
            if key in ("", "NOCLEARID"):
                continue
            if not key.isascii() or not key.isdigit() or key in order:
                raise ValueError(f"Duplicate or malformed CLEAR word ID {key!r}")
            depth[key] = int(cols[0])
            order[key] = len(order)
    return depth, order


def load_speakers(path: pathlib.Path, order: dict[str, int], depth: dict[str, int]):
    """Speaker of each word a stretch covers, with the level of quotation the
    stretch itself stands at (the lowest level of quotation among its words). A stretch
    inside another one wins over it. Returns the map and the number of rows
    that could not be placed."""
    spans = []
    unplaced = 0
    with path.open(encoding="utf-8-sig") as fh:
        header = next(fh).rstrip("\r\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in fh:
            cols = line.rstrip("\r\n").split("\t")
            if len(cols) < len(header):
                unplaced += 1
                continue
            start = word_key(cols[col["CLEAR START"]].strip())
            end = word_key(cols[col["CLEAR END"]].strip())
            speaker = cols[col["SPEAKER (FCBH)"]].strip()
            if start not in order or end not in order or not speaker or order[end] < order[start]:
                unplaced += 1
                continue
            spans.append((order[start], order[end], speaker))
    by_pos = sorted(order, key=order.get)
    if any(order[key] != pos for pos, key in enumerate(by_pos)):
        raise ValueError("CLEAR word positions must form a bijection")
    speaker_of: dict[str, tuple[str, int]] = {}
    # wider stretches first, so that a stretch inside another overwrites it
    for start, end, speaker in sorted(spans, key=lambda s: (s[0], -(s[1] - s[0]))):
        # a stretch may run over words of the narrator; its own level is the
        # lowest level of quotation among its words
        levels = [depth[by_pos[pos]] for pos in range(start, end + 1) if depth[by_pos[pos]] >= 2]
        base = min(levels) if levels else 0
        for pos in range(start, end + 1):
            speaker_of[by_pos[pos]] = (speaker, base)
    return speaker_of, unplaced, len(spans)


def strip_old(cols: list[str]) -> list[str]:
    return [c for c in cols if not (c.startswith("qd=") or c.startswith("qs="))]


def annotate(path: pathlib.Path, depth, speaker_of, stats) -> str:
    """Rewrite one corpus file. Returns its new sha256."""
    lines = path.read_text(encoding="utf-8").split("\n")
    out: list[str] = []
    sentence: list[int] = []  # indexes into `out` of the word rows of the open sentence

    def close():
        if not sentence:
            return
        ids = []
        for i in sentence:
            wid = ""
            for c in out[i].split("\t")[3:]:
                if c.startswith("id="):
                    wid = c[3:]
                    break
            ids.append(wid)
        raw = [depth.get(w, 0) for w in ids]
        src = list(range(len(ids)))  # the word each word takes its level from
        filled = list(raw)
        for k in range(len(ids)):
            if filled[k] == 0:
                nxt = next((j for j in range(k + 1, len(ids)) if raw[j] != 0), None)
                prv = next((j for j in range(k - 1, -1, -1) if raw[j] != 0), None)
                j = nxt if nxt is not None else prv
                if j is not None:
                    filled[k] = raw[j]
                    src[k] = j
        for k, i in enumerate(sentence):
            # A bound ending cannot close a speech in the middle of a word.
            if (k and "class=x" in out[i].split("\t") and ids[k][:-1] == ids[k - 1][:-1]
                    and filled[k - 1]):
                filled[k], src[k] = filled[k - 1], src[k - 1]
            stats["words"] += 1
            if ids[k] not in depth:
                stats["absent"] += 1
            elif raw[k] == 0:
                stats["unaligned"] += 1
            if filled[k] == 0:
                stats["no_level"] += 1
                continue
            extra = [f"qd={filled[k]}"]
            who, base = speaker_of.get(ids[src[k]], ("", 0))
            if who and filled[k] >= 2 and filled[k] == base:
                extra.append(f"qs={who}")
                stats["with_speaker"] += 1
            if filled[k] >= 2:
                stats["quoted"] += 1
            # Preserve the canonical column order on an already marked corpus.
            fields = out[i].split("\t")
            at = next((j for j, field in enumerate(fields)
                       if field.startswith(("fig=", "figg=", "figv="))), len(fields))
            fields[at:at] = extra
            out[i] = "\t".join(fields)
        sentence.clear()

    for line in lines:
        cols = line.split("\t")
        if len(cols) >= 2 and cols[1] == "s":
            close()
            stats["sentences"] += 1
            out.append(line)
        elif len(cols) >= 3 and cols[1] == "w":
            out.append("\t".join(strip_old(cols)))
            sentence.append(len(out) - 1)
        else:
            out.append(line)
    close()
    text = "\n".join(out)
    path.write_text(text, encoding="utf-8", newline="\n")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--corpus", required=True)
    parser.add_argument("--quotes", required=True)
    args = parser.parse_args()
    corpus = pathlib.Path(args.corpus)
    quotes = pathlib.Path(args.quotes)
    depth, order = load_alignment(quotes / ALIGN)
    speaker_of, unplaced, placed = load_speakers(quotes / PROJ, order, depth)
    source = (quotes / "SOURCE.txt").read_text(encoding="utf-8").splitlines()[0].strip() \
        if (quotes / "SOURCE.txt").exists() else "unknown"
    print(f"quotation data: {len(depth)} words, {placed} speaker stretches placed, "
          f"{unplaced} not placed")
    manifest_path = corpus / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.exists() else {}
    for lang_dir in sorted(p for p in corpus.iterdir() if p.is_dir()):
        stats = {k: 0 for k in ("sentences", "words", "absent", "unaligned", "no_level",
                                "quoted", "with_speaker")}
        hashes = {}
        for path in sorted(lang_dir.glob("*.tlr")):
            hashes[path.stem] = annotate(path, depth, speaker_of, stats)
        print(f"{lang_dir.name}: {stats['words']} words; not in the source {stats['absent']}, "
              f"unaligned there {stats['unaligned']}, left without a level {stats['no_level']}; "
              f"inside a quotation {stats['quoted']}, of those with a speaker {stats['with_speaker']}")
        entry = manifest.get("languages", {}).get(lang_dir.name)
        if entry is not None:
            for book, digest in hashes.items():
                if book in entry.get("books", {}):
                    entry["books"][book]["sha256"] = digest
            entry["quotes"] = {"source": source, "attribution": ATTRIBUTION,
                               "files": [ALIGN, PROJ], "word_attributes": ["qd", "qs"],
                               "counts": stats}
    if manifest:
        with open(manifest_path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(manifest, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
