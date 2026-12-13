"""Publish the independent positive portfolio in the nine-point oracle's line format."""
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def main():
    combined={}
    allpos={}
    for k in (14,13):
        cert=json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))
        positive=set()
        for r in cert["records"]:
            key=tuple(r["family"]),tuple(r["weights"])
            data=combined.setdefault(key,dict(masks=r["family"],weights=r["weights"],tree=r["tree"],anchors14=[],anchors13=[]))
            assigned=[i for i,_ in r["maps"]]
            data[f"anchors{k}"].extend(assigned)
            positive.update(assigned)
        allpos[k]=sorted(positive)
    records=sorted(combined.values(),key=lambda r:(len(r["masks"]),r["masks"],r["weights"]))
    text="".join(" ".join(map(str,[9,*r["weights"],len(r["masks"]),*r["masks"]]))+"\n" for r in records)
    (HERE/"Weights9.txt").write_text(text,encoding="ascii")
    (HERE/"Witnesses.json.gz").write_bytes(gzip.compress(json.dumps(records,separators=(",",":")).encode(),compresslevel=8,mtime=0))
    (HERE/"Coverage.json").write_text(json.dumps(dict(confirmed=len(records),covered14=allpos[14],covered13=allpos[13]),indent=1),encoding="ascii")
    print("published",len(records),"weight records covering",len(allpos[14]),len(allpos[13]),flush=True)


if __name__=="__main__":
    main()

