"""Generate the fixed partitions for the two coverage batch proofs."""
from pathlib import Path

ROOT=Path(__file__).resolve().parent
PRE="\nnamespace FiveCover\n\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 32768\n\n"

def join(lemmas):
    if len(lemmas)==1:
        return lemmas[0]
    k=len(lemmas)//2
    return f"(combine_sections {join(lemmas[:k])} {join(lemmas[k:])})"

def main():
    for n,count,targets in ((8,2045,16999),(9,16999,183231)):
        name=f"FivePredicate{n}"
        text=f"import DeckFour.FiveVisit\nimport DeckFour.FiveData{n}\nimport DeckFour.FiveSection\n"
        text+=PRE+f"def checkRow{n} (i : Nat) :=\n  checked {n-1} (FiveRows.get{n-1} i) {targets} FiveRows.get{n} perms{n} (certs{n} i)\n\nend FiveCover\n"
        (ROOT/f"{name}.lean").write_text(text,encoding="utf8")
        groups=[]
        for start in range(0,count,2048):
            stop=min(start+2048,count)
            tag=f"{n}_{start//2048}"
            proofs=[]
            text=f"import DeckFour.{name}\n"+PRE
            for lo in range(start,stop,64):
                hi=min(lo+64,stop)
                lemma=f"checked_{n}_{lo}_{hi}"
                proofs.append(lemma)
                text+=f"private theorem {lemma} : Section checkRow{n} {lo} {hi} :=\n  test_section (by decide +kernel)\n\n"
            group=f"range_{tag}"
            text+=f"theorem {group} : Section checkRow{n} {start} {stop} :=\n  {join(proofs)}\n\nend FiveCover\n"
            (ROOT/f"FiveBatch{tag}.lean").write_text(text,encoding="utf8")
            groups.append((f"DeckFour.FiveBatch{tag}",group))
        text="".join("import "+m+"\n" for m,g in groups)+PRE
        text+=f"theorem allRows{n} : Section checkRow{n} 0 {count} :=\n  {join([g for m,g in groups])}\n\nend FiveCover\n"
        (ROOT/f"FiveAll{n}.lean").write_text(text,encoding="utf8")

if __name__=="__main__":
    main()
