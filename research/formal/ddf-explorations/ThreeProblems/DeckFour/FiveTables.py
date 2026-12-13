"""Write fixed-width tables used by both the coverage and separation proofs."""
from pathlib import Path
from struct import iter_unpack
from TrialChecks import quotient_reps

ROOT=Path(__file__).resolve().parent


def packed(values,width):
    return sum(x << (width*i) for i,x in enumerate(values))


def tree_commands(name, values):
    words=[packed(values[i:i+16],40) for i in range(0,len(values),16)]
    commands=[]
    def subtree(lo,step):
        if lo>=len(words):return "(.leaf 0)"
        if lo+step>=len(words):return f"(.leaf {hex(words[lo])})"
        left=subtree(lo,2*step)
        right=subtree(lo+step,2*step)
        term=f"(.node {left} {right})"
        if len(term)>9000 or step==1:
            key=f"{name}_{lo}_{step}"
            commands.append(f"private def {key} : WordTree := {term}")
            return key
        return term
    top=subtree(0,1)
    commands.append(f"def {name} (i : Nat) : Nat := get {top} i")
    return "\n\n".join(commands)


def main():
    root=ROOT/".build"
    seven=[sum(x << (j*(j-1)//2) for j,x in enumerate(rows)) for rows in quotient_reps(7)]
    entries={7:seven,8:[v[0] for v in iter_unpack("<Q",(root/"reps8.bin").read_bytes())],
             9:[v[0] for v in iter_unpack("<Q",(root/"reps9.bin").read_bytes())]}
    for n,values in entries.items():
        name=f"FiveRows{n}"
        text="import DeckFour.FiveTree\n\nnamespace FiveRows\n\nset_option maxRecDepth 8192\n\n"
        text+=tree_commands(f"get{n}",values)+"\n\nend FiveRows\n"
        (ROOT/f"{name}.lean").write_text(text,encoding="utf8")
    (ROOT/"FiveRows.lean").write_text("".join(f"import DeckFour.FiveRows{n}\n" for n in entries),encoding="utf8")


if __name__=="__main__":
    main()
