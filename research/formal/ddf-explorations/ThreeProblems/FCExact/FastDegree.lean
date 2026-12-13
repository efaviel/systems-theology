import FCExact.BulkSmall

/-! Eager evaluation of marked-family masks and degree witnesses. -/

namespace ThreeProblems.FCExact.FastDegree

open ThreeProblems.FCExact ThreeProblems.FCExact.BulkBits ThreeProblems.FCSeedEight
open ThreeProblems.FCSeedEight.Fast ThreeProblems.FCSearch.Augment

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def powers : Array Nat := #[
  0x8000000000000000000000000000000000,
  0x80000000000000000000000000000000000,
  0x200000000000000000000000000000000000,
  0x400000000000000000000000000000000000,
  0x8000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000,
  0x80000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000,
  0x8000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000000000,
  0x40000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000,
  0x200000000000000000000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000]

def entry (j : Nat) : Nat :=
  if j<35 then (powers[j]?).getD 0 else 2^(vertex pool j)

@[simp] theorem entry_eq (j : Nat) : entry j = 2^(vertex pool j) := by
  by_cases h : j<35
  · have checked : ∀ i : Fin 35, (powers[i.val]?).getD 0 = 2^(vertex pool i.val) := by decide +kernel
    simpa only [entry,ite_eq_left h] using checked ⟨j,h⟩
  · simp [entry,h]

def lift : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,u => withNat u fun z =>
    if z=0 then 0 else withNat z.log2 fun j => entry j ||| lift d (z % 2^j)

@[simp] theorem lift_eq (d u : Nat) : lift d u = liftBits d u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih => simp only [lift,liftBits,withNat_eq,entry_eq,ih]

def exceeds : Nat → Nat → Bool
  | 0,x => x != 0
  | k+1,x => withNat x fun y => y != 0 && exceeds k (y % 2^y.log2)

@[simp] theorem exceeds_eq (k x : Nat) : exceeds k x = SmallDegree.exceeds k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [exceeds,SmallDegree.exceeds,withNat_eq,ih]

def bound (source m d : Nat) (j : Fin 16) :=
  exceeds (if j.val<8 then m-d else 4*m-7*d) (source &&& SmallDegree.selector j)

@[simp] theorem bound_eq (s m d : Nat) (j : Fin 16) : bound s m d j = SmallDegree.boundTest s m d j := by
  simp [bound,SmallDegree.boundTest]

def accepts {m : Nat} {pages : Packed.Pages} {base : List Nat} (d baseBits : Nat)
    (blocks : Array (SmallPackets.Checked m pages base)) (u w : Nat) : Bool :=
  withNat w fun v =>
    if v%4=3 then bound (baseBits ||| lift 4 u) m d ⟨(v/4)%16,Nat.mod_lt _ (by decide)⟩
    else blocks[v/512]?.any fun p => p.packet.items[(v/4)%128]?.any fun z => key z == u

theorem accepts_eq {m d b : Nat} {pages : Packed.Pages} {base : List Nat}
    (hb : b = bits base) (blocks : Array (SmallPackets.Checked m pages base)) :
    accepts d b blocks = SmallPackets.accepts m d pages base blocks := by
  funext u w
  simp only [accepts,SmallPackets.accepts,withNat_eq,hb,bound_eq,lift_eq]

def packet (p : Packet) (baseBits : Nat) (lookup : Nat → Nat) : Bool :=
  decide (p.items.size≤128) && compare 128 select128 p.flags
    (p.items.toList.map (fun e => lookup (ref e)))
    (p.items.toList.map (fun e => baseBits ||| lift 4 (key e)))

theorem packet_eq {b : Nat} {base : List Nat} (h : b = bits base) (p : Packet) (lookup : Nat → Nat) :
    packet p b lookup = p.check base lookup := by
  simp only [packet,Packet.check,source,h,lift_eq]

#print axioms accepts_eq
#print axioms packet_eq

end ThreeProblems.FCExact.FastDegree

