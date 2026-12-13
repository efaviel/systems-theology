"""Independently replay the serialized cells and hash tables in all five seed layers."""
from collections import defaultdict
from pathlib import Path
from Catalogues import read_tables
from functools import reduce
from itertools import combinations
from operator import or_
import re

if not __debug__:
    raise RuntimeError("Run the audit with Python assertions enabled")
root=Path(__file__).resolve().parent
bases,positive7,positive8,keep9=read_tables()
targets=(positive7,positive8,keep9)
marked=[mask for mask in range(128,256) if mask.bit_count()==4]
network=[(j,j+1) for phase in range(8) for j in range(phase%2,7,2)]

def supplied(k,b,u):
    return set(bases[k][b])|{mask for i,mask in enumerate(marked) if u>>i&1}

def verify_packet(k,b,labels,flags):
    # Each flag word selects the lanes on which one adjacent point swap acts.
    assert len(labels)<=128 and len(flags)==28
    assert all(flag>>len(labels)==0 for flag in flags)
    for lane,item in enumerate(labels):
        required,ref=divmod(item,65536)
        image=targets[ref%4][ref//4]
        for flag,(a,c) in zip(flags,network):
            if flag>>lane&1:
                delta=(1<<a)|(1<<c)
                image=[mask^delta if ((mask>>a)^(mask>>c))&1 else mask for mask in image]
        assert set(image)<=supplied(k,b,required),(k,b,lane)

raw={}
for name, large in (("degree-reduced.txt",True),("reduced.txt",False)):
    with (root/".build"/name).open() as f:
        for line in f:
            k,b,n=map(int,line.split())
            entries={u:w for u,w in (map(int,next(f).split()) for _ in range(n))}
            if (k<=6)==large:
                raw[k,b]=entries
assert len(raw)==257

swaps=list(combinations(range(8),2))
def verify_scalar(k,b,u,w):
    expected=raw[k,b][u]
    assert w%4096==expected%4096
    origins=[(expected>>(12+4*i))%16 for i in range(8)]
    labels=list(range(8))
    word=w>>12
    for _ in range(7):
        if not word:break
        digit=word%32
        assert 1<=digit<=len(swaps)
        a,c=swaps[digit-1]
        labels=[c if z==a else a if z==c else z for z in labels]
        word>>=5
    assert word==0 and all(origins[z]==i for i,z in enumerate(labels))
    pattern=targets[w%4][(w>>2)%1024]
    image={sum(1<<labels[i] for i in range(8) if a>>i&1) for a in pattern}
    assert image<=supplied(k,b,u)

chunks={}
tables={}
packets={}
caches={}
empty={}
paths=[*root.glob("Marked*_*.lean"),*root.glob("Batch[789]_*.lean")]
for path in paths:
    for line in path.read_text(encoding="utf-8").splitlines():
        p=re.fullmatch(r"private def p(\d+)_(\d+)v(\d+) : BulkBits.Packet := ⟨#\[([^\]]*)\],\[([^\]]*)\]⟩",line)
        if p:
            k,b,g=map(int,p.groups()[:3])
            items=[int(v,0) for v in p[4].split(",")]
            flags=[int(v,0) for v in p[5].split(",")]
            verify_packet(k,b,items,flags)
            packets[k,b,g]=items
            continue
        p=re.fullmatch(r"private def t(\d+)_(\d+)_cache : ScanCache := ⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+),(0x[0-9a-f]+)⟩",line)
        if p:
            k,b,digits,size_pred,fuel,keys,values=(int(a,0) for a in p.groups())
            caches[k,b]=digits,size_pred+1,fuel,keys,values
            continue
        p=re.fullmatch(r"private def (t\d+_\d+[cp]\d+) : Array Cell := #\[(.*)\]",line)
        if p:
            name,encoded=p.groups()
            data=[]
            for pre,mask,formatName,count,digits,inline in re.findall(r"⟨(\d+),(\d+),(?:(words58|words) (\d+) 0x([0-9a-f]+)|\[([\d,]*)\])⟩",encoded):
                if count:
                    width=58 if formatName=="words58" else 54
                    z=int(digits,16)
                    entries=[]
                    for _ in range(int(count)):
                        entries.append(z%2**width)
                        z>>=width
                    assert z==0
                else:entries=[int(e) for e in inline.split(",") if e]
                assert reduce(or_,(1<<(e%64) for e in entries),0)==int(mask)
                data.append((int(pre),int(mask),entries))
            assert data and len(data)==encoded.count("⟨")
            chunks[name]=data
            continue
        p=re.fullmatch(r"private def t(\d+)_(\d+) : Table := ⟨(.*),#\[([\d,]*)\],(\d+)⟩",line)
        if p:
            k,b=map(int,p.groups()[:2])
            values=sum((chunks[n] for n in re.findall(r"t\d+_\d+[cp]\d+",p[3])),[])
            slots=[int(v) for v in p[4].split(",")]
            tables[k,b]=values,slots,int(p[5])

        p=re.fullmatch(r"private theorem empty\d+ : acceptsFast \(\(Seven\.keep(\d+)\[(\d+)\]\?\)\.getD \[\]\) 0 (\d+) := by decide \+kernel",line)
        if p:
            k,b,w=map(int,p.groups())
            assert raw[k,b].keys()=={0}
            verify_scalar(k,b,0,w)
            empty[k,b]=w

assert set(empty)=={(9,0)} and set(tables)|set(empty)==set(raw)
scalar_count=len(empty)
degree_count=0
visits=defaultdict(int)
for (k,b),(cells,slots,fuel) in tables.items():
    bans={}
    found={}
    for index,(pre,mask,entries) in enumerate(cells):
        pos=pre%len(slots)
        for _ in range(fuel):
            address=slots[pos%len(slots)]
            if address==0 or cells[address-1][0]==pre:break
            pos+=1
        assert address==index+1
        bans[pre]=mask
        for e in entries:
            # A cell stores the next triple index in the six low bits.
            i=e%64;w=e>>6
            assert i<35 and pre<1<<i
            u=pre|(1<<i)
            if k>=7:
                verify_scalar(k,b,u,w)
                scalar_count+=1
            elif w%4==3:
                degree_count+=1
                assert w//4==(raw[k,b][u]>>32)-1
                assert raw[k,b][u]%4==3
                vertex=w//4
                source=supplied(k,b,u)
                hits=sum((a>>(vertex%8))&1 for a in source)
                if vertex<8:
                    assert len(source)-hits>k
                else:
                    assert hits>36-7*(9-k)
            else:
                item=packets[k,b,w//512][(w//4)%128]
                assert item>>16==u and item%65536==raw[k,b][u]%4096
            assert u not in found
            found[u]=w
    assert set(found)==set(raw[k,b])
    if (k,b) in caches:
        digits,size,steps,keys,values=caches[k,b]
        lane=(1<<digits)-1
        assert keys>>(digits*size)==0 and values>>(digits*size)==0
        for pos in range(size):
            code=keys>>(digits*pos)&lane
            if code:
                assert bans[code-1]==(values>>(digits*pos)&lane)
        for pre,out in bans.items():
            pos=pre%size
            for _ in range(steps):
                code=keys>>(digits*pos)&lane
                if code==pre+1:break
                assert code!=0
                pos=(pos+1)%size
            assert code==pre+1 and values>>(digits*pos)&lane==out
    def walk(d,lo,subs):
        # Every earlier subset can exclude a choice for the next triple.
        assert d>0,(k,b,lo,subs)
        visits[k]+=1
        blocked=reduce(or_,(bans.get(s,0) for s in subs),0)
        need=((1<<35)-1)^((1<<lo)-1)
        if need&blocked==need:return
        for i in range(lo,35):
            bit=1<<i
            if not blocked&bit:walk(d-1,i+1,subs+[s|bit for s in subs])
    walk(9-k,0,[0])
lanes=sum(len(items) for items in packets.values())
assert lanes==68612 and len(packets)==650
assert lanes+scalar_count==72341 and degree_count==48085
print(f"Checked {lanes} packet lanes, {scalar_count} scalar embeddings, {degree_count} degree exclusions and all 257 bases.")
print("Visited search nodes by base size:",dict(sorted(visits.items())))


def triangle_moment(row):
    """Sum the cubed product of the three pair codegrees on each triangle."""
    points = range(8)
    incidence = [sum(1 << j for j, block in enumerate(row) if block >> i & 1) for i in points]
    c = {(i, j): (incidence[i] & incidence[j]).bit_count() for i, j in combinations(points, 2)}
    return sum((c[i, j] * c[i, k] * c[j, k]) ** 3 for i, j, k in combinations(points, 3))

boundary = keep9 + [row for row in positive8 if len(row) == 9]
scores = [triangle_moment(row) for row in boundary]
assert len(boundary) == 360 and len(set(scores)) == len(boundary)
print("Distinct triangle moments on all 52 retained and all 360 boundary rows", min(scores), max(scores))
