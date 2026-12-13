"""Resolve the public DDF Scripture inventory against MACULA. No interpretation rules."""
import argparse
import collections
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
VRS = "https://raw.githubusercontent.com/sillsdev/libpalaso/master/SIL.Scripture/Resources/eng.vrs.txt"
DIGEST = "003981c7f43c69b73b60d40a3f35f72e7ee017a686a6fb206f19a1b721157541"
OT = ("Genesis|Exodus|Leviticus|Numbers|Deuteronomy|Joshua|Judges|Ruth|1 Samuel|2 Samuel|1 Kings|2 Kings|"
      "1 Chronicles|2 Chronicles|Ezra|Nehemiah|Esther|Job|Psalm|Proverbs|Ecclesiastes|Song of Songs|Isaiah|"
      "Jeremiah|Lamentations|Ezekiel|Daniel|Hosea|Joel|Amos|Obadiah|Jonah|Micah|Nahum|Habakkuk|Zephaniah|Haggai|Zechariah|Malachi")
NT = ("Matthew|Mark|Luke|John|Acts|Romans|1 Corinthians|2 Corinthians|Galatians|Ephesians|Philippians|Colossians|"
      "1 Thessalonians|2 Thessalonians|1 Timothy|2 Timothy|Titus|Philemon|Hebrews|James|1 Peter|2 Peter|1 John|2 John|3 John|Jude|Revelation")


def mapping(vrs):
    data = vrs.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected versification table")
    lengths, offsets = {}, {}
    for line in data.decode("utf8").splitlines():
        m = re.fullmatch(r"(\w+) (\d+):(\d+)(?:-(\d+))? = (\w+) (\d+):(\d+)(?:-(\d+))?", line)
        if m:
            b,c,i,j,k,d,l,h = m.groups()
            if b == k:
                for v in range(int(i), int(j or i)+1):
                    offsets[b,int(c),v] = (int(d), min(int(h or l), int(l)+v-int(i)))
        elif re.match(r"^\w{3} 1:\d+", line) and "=" not in line:
            for c,n in re.findall(r"(\d+):(\d+)", line):
                lengths[line[:3],int(c)] = int(n)
    return lengths, offsets


def parse(book, passage):
    # English references, including comparisons and single-chapter books.
    text = re.sub(r" \(MT [^)]+\)", "", passage).replace("Psalms ", "Psalm ")
    chapter = 1
    for part in re.split(r", | and | \(compare ", text.rstrip(")")):
        m = re.fullmatch(r"(?:(.+?) )?(?:(\d+):)?(\d+)[ab]?(?:-(?:(\d+):)?(\d+)[ab]?)?", part)
        if not m:
            raise ValueError(part)
        b,c,v,d,w = m.groups()
        book = b or book
        chapter = int(c or chapter)
        yield book,chapter,int(v),int(d or chapter),int(w or v)
        chapter = int(d or chapter)


def compact(refs):
    spans = []
    for c,v in refs:
        if spans and spans[-1][0] == c and spans[-1][2]+1 == v:
            spans[-1][2] = v
        else:
            spans.append([c,v,v])
    return [f"{c}:{v}" + (f"-{w}" if w != v else "") for c,v,w in spans]


def generate(vrs, morph, document=None):
    lengths, offsets = mapping(vrs)
    files, available, base = {}, {}, set()
    for lang, titles in (("hbo",OT),("grc",NT)):
        for i,(title,path) in enumerate(zip(titles.split("|"), sorted((ROOT/"corpus"/lang).glob("*.tlr")), strict=True),1):
            with path.open(encoding="utf8") as f:
                refs = {line.split("ref=",1)[1].split("!")[0] for line in f if "\tw\t" in line}
            code = next(iter(refs)).split()[0]
            files[title] = (code, path.relative_to(ROOT/"corpus").as_posix())
            available[code] = {tuple(map(int,x.split()[1].split(":"))) for x in refs}
            if lang == "grc":
                src, = morph.glob(f"{60+i}-*.txt")
                with src.open(encoding="utf8") as lines:
                    base.update((code,int(t[2:4]),int(t[4:6])) for t in lines if t.strip())
    doc = document or json.loads((REPO/"kernel/conclusions.json").read_text(encoding="utf8"))
    records = [s for s in doc["sources"] if s["kind"] == "Scripture"]
    if len(records) != 861 or len({s["id"] for s in records}) != len(records):
        raise ValueError("Registry inventory changed")
    # Source constructors vary across Lean modules. Reconcile the literal
    # inventory with the compiler's typed projection before using any fields.
    declarations = {sid for f in (REPO / "formal/ddf-lean/DDF/Sources").glob("Scripture*.lean")
                    for sid in re.findall(r'"(SRC\.[^"]+)"', f.read_text(encoding="utf8"))}
    if declarations != {s["id"] for s in records}:
        raise ValueError("Lean and compiled Scripture inventories differ")
    lines = ["#number\tid\tpassage\tblocks (file|verse ranges, semicolon separated)\tomitted in MorphGNT\tmissing in MACULA"]
    for i,s in enumerate(records,1):
        p = s["payload"]
        blocks, omitted, gaps = [], [], []
        for title,c,v,d,w in parse(p["bookName"].replace("Psalms","Psalm"),p["passage"]):
            code,file = files[title]
            refs = []
            for ch in range(c,d+1):
                for a in range(v if ch==c else 1,(w if ch==d else lengths[code,ch])+1):
                    if a>lengths[code,ch]:
                        raise ValueError((p["passage"], ch, a))
                    z = offsets.get((code,ch,a),(ch,a)) if file.startswith("hbo") else (ch,a)
                    # The closing dismissal is part of ACT 19:40 in both Greek streams.
                    if (code,ch,a) == ("ACT",19,41):
                        z = (19,40)
                    if file.startswith("grc") and (code,*z) not in base:
                        omitted.append(f"{code} {ch}:{a}")
                    if z in available[code]:
                        if z not in refs:
                            refs.append(z)
                    else:
                        gaps.append(f"{code} {z[0]}:{z[1]}")
            if refs:
                blocks.append(file+"|"+code+" "+",".join(compact(refs)))
        lines.append("\t".join([str(i),s["id"],p["passage"],";".join(blocks),",".join(omitted) or "-",",".join(gaps) or "-"]))
        if gaps or omitted:
            print(i,p["passage"],"base omissions",omitted,"MACULA gaps",gaps)
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--vrs",type=Path,default=ROOT/"out/eng.vrs",help=VRS)
    ap.add_argument("--morph",type=Path,default=REPO/".treebank_cache/sblgnt/sblgnt-master")
    ap.add_argument("--check",action="store_true")
    args = ap.parse_args()
    result = generate(args.vrs,args.morph)
    index = ROOT/"pipeline/all_ddf_scripture_sources.tsv"
    if args.check:
        if index.read_text(encoding="utf8") != result:
            raise ValueError("Registry drift")
    else:
        index.write_text(result,encoding="utf8",newline="\n")
