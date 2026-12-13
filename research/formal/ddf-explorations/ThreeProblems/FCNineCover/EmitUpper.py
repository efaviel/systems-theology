"""Generate the cached two-invariant certificates for the fourteen-block layer."""

from ast import literal_eval
from pathlib import Path
import sys

from Emit import balance
from Generate import BLOCKS, HERE, WEIGHT, degree, list_nat, read, refined


def hslot(v):
    return (v ^ (v>>11) ^ (v>>29) ^ (v>>47)) % 2048


def key_tables(name, keys):
    buckets=[[] for _ in range(2048)]
    for key in sorted(set(keys)):
        buckets[hslot(key)].append(key)
    parts, names = [], []
    for i in range(0,2048,128):
        n=name+str(i//128)
        names.append(n)
        data=",\n  ".join(",".join(map(list_nat,buckets[j:j+8])) for j in range(i,i+128,8))
        parts.append(f"private def {n} : Array (List Nat) := #["+data+"]\n")
    parts += [f"private def {name}Pages := #["+",".join(names)+"]\n",
              f"def {name} (v : Nat) : Bool := bucketAllows {name}Pages v\n"]
    return "\n".join(parts)


def joint_generation(rows, witness):
    weak=lambda a:degree(a)*(1<<32)+sum(WEIGHT[x&y] for x in a for y in a)
    keys=set(map(weak,rows)); result=[]; fallback=0; explicit=0
    for a, old in zip(rows,witness):
        digits,perms=literal_eval(old)
        count=degree(a)
        weight=sum(WEIGHT[x&y] for x in a for y in a)
        lookup={g:sum(WEIGHT[g&b] for b in a) for g in BLOCKS}
        sums=[0]*512
        for v in range(1,512):
            bit=v&-v
            sums[v]=sums[v-bit]+32**sum(bool(bit&b) for b in a)
        q,l=0,[];it=iter(perms)
        for i,g in enumerate(BLOCKS):
            choice=(digits>>(4*i))%16
            p=next(it) if choice==15 else None
            if g not in a:
                for j,b in enumerate(a):
                    deg=count+31*sums[g&~b]-31*sums[b&~g]//32
                    pair=weight+2*(lookup[g]-lookup[b]-WEIGHT[g&b]+WEIGHT[b])
                    if (deg<<32)+pair not in keys:
                        choice=j
                        break
                else:
                    fallback+=1
            if choice==15:
                assert p is not None
                l.append(p)
                explicit+=1
            q += choice << (4*i)
        assert next(it,None) is None
        result.append(f"({q},{list_nat(l)})")
    print(f"strong tests={fallback} permutations={explicit}",flush=True)
    return keys,result


def prepare(dest):
    rows=read(13)
    witness=(HERE/".build"/"cases13.txt").read_text().splitlines()
    assert len(rows)==len(witness)
    ws,cert=joint_generation(rows,witness)
    (HERE/".build"/"joint13.txt").write_text("\n".join(cert),encoding="ascii")
    s="""import FCNineCover.Joint
import FCNineCover.Refined
import FCNineCover.Data13
import FCNineCover.Data14

/-! # Certified fingerprints for replacement among thirteen-block rows -/

namespace ThreeProblems.FCNineCover.Upper

open ThreeProblems.FCExact.Catalogue

def bucketAllows (pages : Array (Array (List Nat))) (v : Nat) : Bool :=
  let k := (v ^^^ (v >>> 11) ^^^ (v >>> 29) ^^^ (v >>> 47))%2048
  ((pages[k/128]?.getD #[])[k%128]?.getD []).contains v

"""
    s+=key_tables("weak",ws)+"\n"+key_tables("strong",map(refined,rows))
    s+="""
def fingerprint : Invariant 9 := refineAt packedNine
  (deepInvariant 9 nineWeight (fun a b _ hb => weights_correct ⟨a &&& b,Nat.and_lt_two_pow a hb⟩))
  19885063143424

def guardedFingerprint := guarded weak fingerprint
def evaluate := prepare weak fingerprint strong keep14

def page (n : Nat) : List (List Nat) := (pages13[n]?.getD #[]).toList.map (row9 13)

def Agree (rows : List (List Nat)) : Prop :=
  ∀ A ∈ rows, Good 9 A ∧ strong (guardedFingerprint.value A) = true

theorem agreeJoin {x y : List (List Nat)} (hx : Agree x) (hy : Agree y) : Agree (x++y) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hy r h

abbrev Done (rows : List (List Nat)) := Checked 9 guardedFingerprint.value strong keep14 fourBlocks rows

theorem done_of_check {rows : List (List Nat)} {ws : List (Nat × List Nat)}
    (ok : layerBy evaluate fourBlocks rows ws) : Done rows :=
  checked_of_layerBy (fun A _ g hg w => prepare_eq weak fingerprint strong keep14 A g hg w) ok

end ThreeProblems.FCNineCover.Upper
"""
    (dest/"UpperKeys.lean").write_text(s,encoding="utf-8",newline="\n")
    return cert


def sample(cert,dest):
    s="""import FCNineCover.UpperKeys

namespace ThreeProblems.FCNineCover.Upper.Pilot

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private theorem rows : Agree ((page 0).take 4) := facts_of_check (by decide +kernel)
"""
    for j in range(4):
        s+=f"\ntheorem row{j} : Done ((page 0).drop {j} |>.take 1) :=\n  done_of_check (ws:=[{cert[j]}]) (by decide +kernel)\n"
    (dest/"UpperGuardSample.lean").write_text(s+"\nend ThreeProblems.FCNineCover.Upper.Pilot\n",
                                            encoding="utf-8",newline="\n")


if __name__=="__main__":
    sample(prepare(HERE),HERE)
