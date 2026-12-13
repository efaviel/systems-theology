"""Extract monotone internal flow increments shared by all leaves below a node."""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from GenerateTraces import MODES, trace

BASE = Path(__file__).resolve().parent
BUILD = BASE / ".build"

def compact(data):
    n = data["n"]
    size = 2**n
    generators = frozenset(data["family"])
    weights = data["weights"]
    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]
    perms = [[sum(1<<j for i,j in enumerate(p) if s>>i&1) for s in range(size)]
             for p in data["permutations"]]
    flow = Counter()
    history = []
    nodes = iter(data["nodes"])
    result = []
    def go(yes,no,group):
        mark = len(history)
        token,paths = next(nodes)
        idx = len(result)
        result.append(None)
        for amount,*refs in paths:
            for signed in refs:
                key = abs(signed)-1
                if key < 4*size:
                    continue
                key -= 4*size
                delta = amount if signed > 0 else -amount
                flow[key] += delta
                if not flow[key]:
                    del flow[key]
                history.append((key,delta))
        if not token:
            common = {}
            adjusted = prices.copy()
            for edge,value in flow.items():
                u,g=divmod(edge,size)
                assert value > 0 and (g in generators or g in yes)
                v=u|g
                # These implications already hold from a forced terminal.
                # Removing their flow can only increase the leaf lower bound.
                if u in no or v in yes:
                    continue
                key=u+size*g
                common[key]=common.get(key,0)+value
                adjusted[u] += value
                adjusted[v] -= value
            lower=sum(v if a in yes else 0 if a in no else min(0,v)
                      for a,v in enumerate(adjusted))
            if lower < 0:
                raise ValueError(("leaf bound", idx,lower))
            def zero(neg,pos):
                j=0
                for a in neg:
                    while adjusted[a]<0:
                        while j<len(pos) and adjusted[pos[j]]<=0:
                            j+=1
                        if j==len(pos):
                            raise ValueError(("missing shortcut",idx,a))
                        b=pos[j]
                        delta=min(-adjusted[a],adjusted[b])
                        assert delta>0 and (a in no or b in yes)
                        key=a+size*b+size*size
                        common[key]=common.get(key,0)+delta
                        adjusted[a]+=delta
                        adjusted[b]-=delta
            zero([s for s,v in enumerate(adjusted) if v<0 and s not in no],
                 sorted(s for s in yes if adjusted[s]>0))
            zero([s for s,v in enumerate(adjusted) if v<0],
                 [s for s,v in enumerate(adjusted) if v>0])
            assert not any(adjusted)
        else:
            s=token-1
            orbit=frozenset(p[s] for p in group)
            j,left=go(yes | {s},no,[p for p in group if p[s]==s])
            k,right=go(yes,no|orbit,[p for p in group if all(p[t] in orbit for t in orbit)])
            def allowed(key):
                tag,field=divmod(key,size*size)
                u,a=divmod(field,size)
                return (a in no or u in yes) if tag else (u in generators or u in yes)
            common={key:min(v,right[key]) for key,v in left.items()
                    if key in right and allowed(key)}
            for child,r in ((j,left),(k,right)):
                delta=[]
                for key,x in r.items():
                    amount=x-common.get(key,0)
                    if amount:
                        delta.append((key,amount))
                result[child] = [result[child][0],delta]
        while len(history)>mark:
            key,delta=history.pop()
            flow[key] -= delta
            if not flow[key]:
                del flow[key]
        result[idx]=[token,None]
        return idx,common
    root,common=go(set(),set(),perms)
    result[root][1]=list(common.items())
    assert next(nodes,None) is None
    return result

def prepare(i,force=False):
    src=BUILD/f"nine{i:02d}-{MODES[i]}.json"
    if force or not src.is_file():
        src=trace(i)
    data=json.loads(src.read_bytes())
    result=compact(data)
    out = data.copy()
    out["nodes"] = [[t,[key+2*(1<<(2*data["n"]))*v for key,v in moves]]
                    for t,moves in result]
    dest=BUILD/f"transfer{i:02d}.json"
    dest.write_text(json.dumps(out,separators=(",",":")),encoding="ascii")
    lengths=[len(deltas) for _,deltas in result]
    print(i,len(result),sum(lengths),max(lengths),dest.stat().st_size,flush=True)
    return dest

def main():
    parser=ArgumentParser()
    parser.add_argument("--row",type=int,nargs="+",default=list(range(13)))
    parser.add_argument("--regenerate",action="store_true")
    args=parser.parse_args()
    for i in args.row:
        prepare(i,args.regenerate)

if __name__ == "__main__":
    main()

