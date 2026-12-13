"""Package the subset and permutation witnesses for kernel checking."""
from pathlib import Path
from struct import unpack_from

ROOT=Path(__file__).resolve().parent
BUILD=ROOT/".build"


def tree(name, words):
    definitions=[]
    def build(offset, stride):
        if offset>=len(words):
            return "(.leaf 0)"
        if offset+stride>=len(words):
            return f"(.leaf {hex(words[offset])})"
        children = build(offset,stride*2), build(offset+stride,stride*2)
        term=f"(.node {children[0]} {children[1]})"
        if len(term)>4096 or stride==1:
            chunk=f"{name}_{offset}_{stride}"
            definitions.append(f"private def {chunk} : FiveRows.WordTree := {term}")
            return chunk
        return term
    top=build(0,1)
    definitions.append(f"def {name} (i : Nat) := {top}.word i")
    return "\n\n".join(definitions)


def emit(n):
    data=(BUILD/f"cert{n}.bin").read_bytes()
    pos=0
    certs=[]
    while pos<len(data):
        count,=unpack_from("<H",data,pos)
        pos+=2
        assert count<=256
        blob=0
        for k in range(count):
            x,idx,p=unpack_from("<BII",data,pos)
            pos+=9
            entry=1+x+(idx<<8)+(p<<26)
            assert entry < 1<<40
            blob+=entry << (40*k)
        certs.append(blob)
    assert len(certs)==(2045 if n==8 else 16999)
    permdata=(BUILD/f"perms{n}.bin").read_bytes()
    perms=[]
    for i in range(0,len(permdata),n):
        p=permdata[i:i+n]
        assert sorted(p)==list(range(n))
        fd=sum(x<<(4*j) for j,x in enumerate(p))
        inv=sum(j<<(4*x) for j,x in enumerate(p))
        bits=sum(1<<(9*j+x) for j,x in enumerate(p))
        perms.append(fd+(inv<<36)+(bits<<72))
    text="import DeckFour.FiveTree\n\nnamespace FiveCover\n\nset_option maxRecDepth 16384\n\n"
    text+=tree(f"perms{n}",perms)+"\n\n"+tree(f"certs{n}",certs)
    (ROOT/f"FiveData{n}.lean").write_text(text+"\n\nend FiveCover\n",encoding="utf8")


if __name__=="__main__":
    emit(8)
    emit(9)
