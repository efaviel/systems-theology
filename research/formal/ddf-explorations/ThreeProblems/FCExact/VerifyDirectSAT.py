"""Replay all twelve-block SAT witnesses and learned clauses using arbitrary-precision integers."""
from pathlib import Path
import json

from DirectSAT import WORK,base_clauses,key_clause,records


def source_rows(name):
    result=[]
    for line in (WORK/name).read_text().splitlines():
        m,*row=map(int,line.split())
        if len(row)!=m or len(set(row))!=m:
            raise ValueError("malformed family")
        result.append(row)
    return sorted(result)


def masks(clause):
    return (sum(1<<(x-1) for x in set(clause) if x>0),
            sum(1<<(-x-1) for x in set(clause) if x<0))


def contradicted(table,block,hints):
    # Unit propagation starts by assigning the negation of the putative consequence.
    false,true=block
    if false & true:
        return True
    for h in hints:
        if not 1<=h<=len(table):
            raise ValueError("forward clause reference")
        p,n=table[h-1]
        plus,minus=p & ~false,n & ~true
        if not plus and not minus:
            return True
        if not minus and plus.bit_count()==1 and not (plus & true):
            true |= plus
        elif not plus and minus.bit_count()==1 and not (minus & false):
            false |= minus
        else:
            raise ValueError("nonunit propagation hint")
    return False


def replay():
    old=source_rows("n7.txt")
    positive=[source_rows("used7.txt"),source_rows("used8.txt")]
    permitted={42,129,278,293,306,406,480,590,607,936,938}
    pool=[s for s in range(128,256) if s.bit_count()==4]
    count=steps=marks=hint_count=0
    for k,b,original in records():
        raw=json.loads((WORK/"direct12"/f"{k}-{b:03d}.json").read_text())
        base=[r for r in old if len(r)==k][b]
        keys=raw["witnesses"]
        d=raw["d"]
        if d+k!=12 or d not in range(3,7):
            raise ValueError("wrong minimum degree")
        for u,w in keys:
            kind=w%4
            row=(w%65536)//4
            if kind not in (0,1) or (kind==1 and row not in permitted) or not 0<=u<1<<35:
                raise ValueError("unpermitted witness")
            perm=[w>>(16+4*i)&15 for i in range(8)]
            if sorted(perm)!=list(range(8)):
                raise ValueError("invalid permutation")
            available=set(base) | {c for i,c in enumerate(pool) if u>>i&1}
            for a in positive[kind][row]:
                pulled=sum(1<<i for i,p in enumerate(perm) if a>>p&1)
                if pulled not in available:
                    raise ValueError("source subfamily missing")
        core=base_clauses(d,base)
        ids=raw["base_ids"]
        if ids!=sorted(set(ids)) or any(not 0<=j<len(core) for j in ids):
            raise ValueError("bad selection of cardinality clauses")
        clauses=[masks(core[j]) for j in ids]+[masks(key_clause(u)) for u,w in keys]
        for c,hs in raw["steps"]:
            block=masks(c)
            if not contradicted(clauses,block,hs):
                raise ValueError("learned clause has no contradiction")
            clauses.append(block)
            hint_count+=len(hs)
        if clauses[-1]!=(0,0):
            raise ValueError("missing empty clause")
        count+=1
        steps+=len(raw["steps"])
        marks+=len(keys)
    if count!=131:
        raise ValueError("wrong number of old bases")
    print(f"{count} minimum-degree bases, {marks} marked embeddings, {steps} learned clauses, {hint_count} propagation hints")


if __name__=="__main__":
    replay()

