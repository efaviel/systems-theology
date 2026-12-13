"""Select a small positive certificate catalogue and identify the anchors it covers."""
from collections import Counter
import heapq
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
OFFSET=243


def bits(ids):
    return sum(1<<i for i in ids)


def upto(path,maxrow):
    with path.open(encoding="utf-8-sig") as f:
        for i,line in enumerate(f,1):
            if i>maxrow:
                break
            yield i,line


def sources():
    records={}
    for size in range(5,13):
        rows={}
        for directory in (WORK/f"p{size}",WORK/f"p{size}b"):
            for tree in directory.glob("*.tree"):
                source=tree.with_suffix(".json")
                if not source.exists():
                    continue
                i=int(tree.stem)
                if i not in rows or tree.stat().st_size < rows[i].stat().st_size:
                    rows[i]=tree
        if not rows:
            continue
        blocks={i:list(map(int,line.split()[1:])) for i,line in upto(WORK/f"patterns{size}.txt",max(rows)) if i in rows}
        for i,line in upto(WORK/f"coverage{size}.txt",max(rows)):
            if i not in rows:
                continue
            tree=rows[i]
            row=json.loads(tree.with_suffix(".json").read_text())
            assert row["status"]=="pass" and blocks[i]==row["family"]
            k,*data=map(int,line.split())
            b=bits(data[:k])|bits([i+OFFSET for i in data[k+1:]])
            assert len(data[k+1:])==data[k]
            records[tuple(row["family"])]=(b,row["weights"],tree)
    for size,labels,filename in ((14,("r14","r14b","r14c"),"o9_14.txt"),(13,("r13","r13b","r13c","r13finish"),"o9newA.txt")):
        anchors=[list(map(int,line.split()[1:])) for line in (HERE.parent/"FCExact"/".build"/filename).read_text().splitlines()]
        for folder in labels:
            for tree in (WORK/folder).glob("*.tree"):
                source=tree.with_suffix(".json")
                if not source.exists():
                    continue
                row=json.loads(source.read_text())
                i=int(tree.stem)
                assert anchors[i-1]==row["family"] and row["status"]=="pass"
                f=tuple(row["family"])
                b=1<<(i+(OFFSET if size==13 else 0))
                if f not in records or tree.stat().st_size < records[f][2].stat().st_size:
                    records[f]=(b,row["weights"],tree)
    return records


def portfolio(records):
    target=0
    heap=[]
    for f,(b,w,t) in records.items():
        target|=b
        heapq.heappush(heap,(-b.bit_count(),t.stat().st_size,f))
    pending=target
    result=[]
    while pending:
        score,sz,f=heapq.heappop(heap)
        b,w,t=records[f]
        fresh=b&pending
        if not fresh:
            continue
        if -score!=fresh.bit_count():
            heapq.heappush(heap,(-fresh.bit_count(),sz,f))
            continue
        ids=[i for i in range(1,OFFSET+3804) if fresh>>i&1]
        result.append(dict(family=f,weights=w,tree=str(t.relative_to(WORK)),assigned14=[i for i in ids if i<=OFFSET],
                           assigned13=[i-OFFSET for i in ids if i>OFFSET]))
        pending &= ~fresh
    return result


def main():
    records=sources()
    result=portfolio(records)
    a=sorted(i for r in result for i in r["assigned14"])
    b=sorted(i for r in result for i in r["assigned13"])
    assert len(a)==len(set(a)) and len(b)==len(set(b))
    assert not ({22,56,187,215}&set(a))
    # This trial selection can differ from the published anchor catalogue.
    (WORK/"PositiveWeights.txt").write_text("".join(" ".join(map(str,[9,*r["weights"],len(r["family"]),*r["family"]]))+"\n" for r in result),encoding="ascii")
    (WORK/"portfolio.json").write_text(json.dumps(result,separators=(",",":")),encoding="ascii")
    print("Candidates",len(records),"selected",len(result),"distribution",dict(Counter(len(r["family"]) for r in result)),
          "covered",len(a),len(b),flush=True)


if __name__=="__main__":
    main()

