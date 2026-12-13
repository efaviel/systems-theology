"""Emit the triangular representatives used by the five-deck finite checks."""
from pathlib import Path
from struct import pack
from time import perf_counter
from HigherChecks import canonical
from TrialChecks import quotient_reps


def triangle(rows):
    return sum(r << (j*(j-1)//2) for j,r in enumerate(rows))


def representatives(rows):
    targets = {}
    trials = valid = maximal = 0
    for r in rows:
        m = len(r)
        max_degree = max(x.bit_count() for x in r)
        for x in range(1<<m):
            trials+=1
            if x.bit_count()<max_degree:
                continue
            maximal+=1
            if any(col & ~x for i,col in enumerate(r) if x>>i & 1):
                continue
            valid+=1
            s = r+(x,)
            key = canonical(s)
            if key not in targets or triangle(s)<triangle(targets[key]):
                targets[key]=s
    new=sorted(targets.values(),key=triangle)
    print("size",len(rows[0])+1,"total",trials,"maximal trials",maximal,
          "valid maximal",valid,"types",len(new),flush=True)
    return new


def main():
    base=Path(__file__).resolve().parent/".build"
    base.mkdir(exist_ok=True)
    rows=list(quotient_reps(7))
    for n,want in [(8,16999),(9,183231)]:
        start=perf_counter()
        rows=representatives(rows)
        assert len(rows)==want
        with (base/f"reps{n}.bin").open("wb") as dst:
            for r in rows:
                dst.write(pack("<Q",triangle(r)))
        print("exported",n,round(perf_counter()-start,2),"seconds",flush=True)
        canonical.cache_clear()


if __name__ == "__main__":
    main()
