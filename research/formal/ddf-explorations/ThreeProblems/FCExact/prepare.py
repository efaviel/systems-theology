"""Extract four-set families and candidate integer weights from the frozen Liu V1 index."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
import gzip

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
INDEX = ROOT / "LiuV1.json.gz"
# Original data from Mingchang Liu, MIT license in LiuLicense.txt.
# https://raw.githubusercontent.com/michaeliu4/frankl-complete-four-sets/V1/fc49/certificate_index.json
DIGEST = "0e0132fa24ebfefb660454fa4514c1fa0752bd2df5576a83238483a230c143ed"


def catalogue():
    WORK.mkdir(exist_ok=True)
    data = gzip.decompress(INDEX.read_bytes())
    if sha256(data).hexdigest() != DIGEST:
        raise RuntimeError("Unrecognized index")
    rows = json.loads(data)
    if len(rows) != 4333:
        raise RuntimeError("Wrong number of index records")
    for d in rows:
        a = d["A"]
        if len(a) != d["blocks"] or len(set(a)) != len(a) or any(
            type(v) is not int or v < 0 or v >= 1 << d["n"] or v.bit_count() != 4 for v in a
        ):
            raise RuntimeError("Malformed family")
    return rows


def prepare():
    rows = catalogue()
    for prefix, n, status, lo, hi, count in (
        ("n7", 7, "NonFC", 1, 9, 309), ("n8", 8, "NonFC", 9, 11, 68),
        ("c8", 8, "FC", 5, 7, 630), ("p7", 7, "FC", 1, 10, 344),
        ("p8", 8, "FC", 1, 12, 3610)
    ):
        groups = [d["A"] for d in rows if d["n"] == n and d["status"] == status
                  and lo <= d["blocks"] <= hi]
        if len(groups) != count:
            raise RuntimeError(f"{prefix} has {len(groups)} types, expected {count}")
        print(prefix, sorted(Counter(map(len, groups)).items()), flush=True)
        (WORK / (prefix + ".txt")).write_text(
            "".join(" ".join(map(str, [len(a), *a])) + "\n" for a in groups)
        )


if __name__ == "__main__":
    prepare()
