"""Check the eleven-core manifest and checkpoint, optionally archive a full run."""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path


DIGEST = "b35a0160321c0524d879d29ba770e8d9c3f0051d80640d99f57d33b11b5c4504"
FIELDS = ("Cores", "Prior", "Investigated", "Symbolic", "Order14", "Order15",
          "Compared14", "Compared15", "Eligible11", "Eligible12", "Eligible13",
          "Eligible14", "Eligible15", "KeyPairs", "MomentPairs", "FullPairs", "DualPairs")
BUILD = Path(".build/eleven-classes")


def read_bytes(path):
    raw = path.read_bytes()
    return gzip.decompress(raw) if raw.startswith(b"\x1f\x8b") else raw


def write_archive(path, raw):
    with path.open("wb") as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0, compresslevel=9) as z:
            z.write(raw)
    assert read_bytes(path) == raw


def default_path(local, durable):
    return local if local.exists() else Path(durable)


def check(args):
    manifest_path = args.manifest or default_path(BUILD / "manifest.json", "ElevenManifest.json.gz")
    manifest_bytes = read_bytes(manifest_path)
    manifest = json.loads(manifest_bytes)
    assert (manifest["Version"], manifest["Digest"], manifest["Words"], manifest["Raw"], manifest["Types"]) == (
        "eleven-canonical-prefix-1", DIGEST, 81417546, 51938841, 27799259)
    shards = manifest["Shards"]
    assert len(shards) == 27735
    total = 0
    previous = None
    for index, shard in enumerate(shards):
        assert shard["ID"] == index and shard["Begin"] == total
        assert 0 < shard["Count"] <= 1024 and shard["First"] <= shard["Last"]
        if previous is not None:
            assert (previous["Prefix"], previous["Last"]) < (shard["Prefix"], shard["First"])
        total += shard["Count"]
        previous = shard
    assert total == 27799259 and len({s["Prefix"] for s in shards}) == 850
    payload = BUILD / "cores.bin"
    if payload.exists():
        digest = sha256()
        with payload.open("rb") as f:
            for b in iter(lambda: f.read(1 << 20), b""):
                digest.update(b)
        assert payload.stat().st_size == 8*total and digest.hexdigest() == DIGEST
    path = args.checkpoint or default_path(BUILD / "census-v1.jsonl", "ElevenCounts.jsonl.gz")
    raw = read_bytes(path)
    if raw and not raw.endswith(b"\n"):
        assert args.partial, "checkpoint has a partial final record"
        raw = raw[:raw.rfind(b"\n")+1]
    rows = {}
    sums = Counter()
    methods = Counter()
    for line in raw.splitlines():
        row = json.loads(line)
        i = row["Shard"]
        assert 0 <= i < len(shards) and i not in rows
        assert row["Version"] == "eleven-inverse-weight-1" and row["Manifest"] == DIGEST
        assert row["Count"] == shards[i]["Count"]
        s = row["Numbers"]
        assert all(type(x) is int and x >= 0 for x in s.values())
        assert s["Cores"] == row["Count"] == s["Prior"] + s["Investigated"]
        assert 0 <= s["Symbolic"] <= s["Investigated"] <= s["Eligible11"]
        assert s["FullPairs"] == 0
        rows[i] = row
        sums.update(s)
        methods[row.get("Method", "extension")] += 1
    assert len(rows) == len(shards) or args.partial
    digest = sha256()
    ordered = bytearray()
    for i in sorted(rows):
        row = rows[i]
        s = row["Numbers"]
        digest.update((" ".join(map(str, [i, row["Count"], *[s.get(k, 0) for k in FIELDS]]))+"\n").encode("ascii"))
        if args.archive:
            keep = {k: v for k, v in row.items() if k != "Seconds"}
            ordered.extend((json.dumps(keep, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii"))
    print("shards", len(rows), "of", len(shards), "cores", sums["Cores"], "of", total)
    print("methods", dict(methods))
    print("totals", dict(sorted(sums.items())))
    print("ordered scientific SHA-256", digest.hexdigest())
    if args.archive:
        assert len(rows) == len(shards), "archive requires all canonical shards"
        write_archive(Path("ElevenManifest.json.gz"), manifest_bytes)
        write_archive(Path("ElevenCounts.jsonl.gz"), bytes(ordered))
        print("compressed checkpoint SHA-256", sha256(Path("ElevenCounts.jsonl.gz").read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--partial", action="store_true")
    parser.add_argument("--archive", action="store_true")
    check(parser.parse_args())
