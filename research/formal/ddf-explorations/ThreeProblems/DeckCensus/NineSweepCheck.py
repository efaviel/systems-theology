"""Independently reconstruct and audit the fourteen-point sweep partition."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
from struct import pack
import gzip
import json

VERSION = "fourteen-nine-1"
DATABASE = "ThirteenCounts.jsonl.gz"
BASE_SHA = "5b1e4bd334771f68ba1b627e2a741cda7ffce9a529d20956f77fba213ec59701"
FIELDS = ("Raw", "Kept", "Types", "Restored", "Removable", "SmallComponents", "HeightTwo",
          "OneMiddle", "Ordinal", "Tall", "TwoChain", "Candidates", "Moment", "Block",
          "Star", "Flag", "Eight", "Nine", "Hits", "OrientedPrefixes")


def decode(word):
    return tuple((word >> (4*i)) & 15 for i in range(word >> 56))


def further(prefix, target):
    if len(prefix) == target:
        yield prefix
    else:
        for d in range(prefix[-1], len(prefix)+1):
            yield from further(prefix + (d,), target)


def encode(digits):
    return (len(digits) << 56) | sum(d << (4*i) for i, d in enumerate(digits))


def manifest():
    raw = gzip.decompress(Path(DATABASE).read_bytes())
    assert sha256(raw).hexdigest() == BASE_SHA
    base = [json.loads(line) for line in raw.splitlines()]
    assert len(base) == 11818
    expected = set()
    for row in base:
        prefix = decode(row["Job"])
        n = min(14, len(prefix) + sum(t <= row["Count"]["Raw"]
                                      for t in (300000, 4000000, 24000000)))
        for d in further(prefix, n):
            job = encode(d)
            assert job not in expected
            expected.add(job)
    assert len(expected) == 178108
    digest = sha256(b"".join(pack(">Q", job) for job in sorted(expected))).hexdigest()
    return expected, digest


def audit(path):
    expected, fingerprint = manifest()
    pilot = [tuple(int(c, 16) for c in s.strip())
             for s in Path("NinePilotJobs.txt").read_text().splitlines()
             if s.strip() and not s.startswith("#")]
    data = path.read_bytes()
    if path.suffix == ".gz":
        data = gzip.decompress(data)
    if data and not data.endswith(b"\n"):
        raise ValueError("Torn final record; resume the runner before final audit")
    jobs, count, disjoint = {}, Counter(), Counter()
    rule_counts=Counter()
    extra_shapes=Counter()
    core14=core15=0
    for line in data.splitlines():
        r = json.loads(line)
        job = r["Job"]
        assert r["Version"] == VERSION and r["Manifest"] == fingerprint
        assert job in expected and job not in jobs
        s = r["Count"]
        rules = r.get("Rules", 1)
        assert rules in (1,2)
        rule_counts[rules]+=1
        extra_shapes["comparable"]+=r.get("ComparableMiddle",0)
        extra_shapes["incomparable"]+=r.get("IncomparableMiddle",0)
        two_middle = r.get("ComparableMiddle",0) + r.get("IncomparableMiddle",0)
        assert isinstance(two_middle,int) and two_middle >= 0 and (rules==2 or not two_middle)
        assert set(s) == set(FIELDS) and all(isinstance(x, int) and x >= 0 for x in s.values())
        assert s["Restored"] <= s["Types"]-s["Restored"] <= s["Kept"] <= s["Raw"]
        assert sum(s[key] for key in FIELDS[4:11]) + two_middle <= s["Types"]
        stages = [s[key] for key in FIELDS[11:19]]
        assert stages == sorted(stages, reverse=True)
        assert len(r["Witnesses"] or []) == s["Hits"]
        jobs[job] = s
        count.update(s)
        ds = decode(job)
        if all(ds[:min(len(ds),len(p))] != p[:min(len(ds),len(p))] for p in pilot):
            disjoint.update(s)
            outside=s["Types"]-sum(s[key] for key in FIELDS[4:9])
            if not s["Hits"]:
                core14+=outside
                if not s["Nine"]:
                    core15+=outside
    h = sha256()
    for job in sorted(jobs):
        h.update(pack(">21Q", job, *(jobs[job][key] for key in FIELDS)))
    print(f"{len(jobs):,}/{len(expected):,} independently reconstructed disjoint jobs. Manifest {fingerprint}.")
    print("All completed counts", dict(count))
    print("Outside the fixed pilot", dict(disjoint))
    print("Rules and extra two-middle skips", dict(rule_counts), dict(extra_shapes))
    print("Stable ordered-counts SHA256", h.hexdigest())
    fixed=Path("FourteenFixed.jsonl").read_bytes()
    assert sha256(fixed).hexdigest()=="a64e1daefd268181d32ac2066a43ee2d5baeec5cb5709e2116d28445d3b959cd"
    fixed_rows=[json.loads(line) for line in fixed.splitlines()]
    assert len(fixed_rows)==len(pilot) and all(not item["nine"] for item in fixed_rows)
    settled=sum(item["types"]-sum(item[f] for f in ("removable","small","heightTwo","oneMiddle","ordinal"))
                for item in fixed_rows)
    from NineClasses import calculated, union
    families=calculated()
    structural14=union(14,families)
    structural15=union(15,families)
    print(f"Distinct exclusions including the fixed pilot and these jobs: "
          f"m=14: {structural14+settled+core14:,}; "
          f"m=15: {structural15+3*(settled+core15):,}.")
    if len(jobs) == len(expected):
        assert count["Types"] == 1338193159771
        print("FULL fourteen-point published total recovered.")
    return jobs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    result = audit(args.checkpoint)
    if args.compare:
        replay = audit(args.compare)
        assert replay and all(result.get(job) == s for job, s in replay.items())
        print(f"Identical counters for all {len(replay)} replayed jobs.")
