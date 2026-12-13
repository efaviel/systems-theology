import FCSeedEight.Swaps

/-! Simultaneous point relabeling in 256-bit lanes. Each lane remains an
independent copy of the subset lattice on eight labeled points. -/

namespace ThreeProblems.FCExact.BulkBits

open ThreeProblems.FCSeedEight.Fast

def slice (x i : Nat) : Nat := (x >>> (256*i)) % 2^256

theorem slice_bit (x i b : Nat) (h : b<256) :
    (slice x i).testBit b = x.testBit (256*i+b) := by
  simp only [slice,Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,Nat.testBit_shiftRight]

def periodic (n src packed : Nat) : Bool :=
  decide (packed % 2^256 = src) &&
  decide ((packed >>> 256) % 2^(256*(n-1)) = packed % 2^(256*(n-1)))

theorem periodic_bit {n a x : Nat} (h : periodic n a x) {i b : Nat} (hi : i<n) (hb : b<256) :
    x.testBit (256*i+b) = a.testBit b := by
  obtain ⟨base, step⟩ := Bool.and_eq_true_iff.mp h
  have hh := of_decide_eq_true base
  have hs := of_decide_eq_true step
  induction i with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.testBit_mod_two_pow,hb,decide_true,Bool.true_and] using congrArg (fun z : Nat => z.testBit b) hh
  | succ i ih =>
    have small : 256*i+b < 256*(n-1) := by omega
    have eq := congrArg (fun z : Nat => z.testBit (256*i+b)) hs
    simp only [Nat.testBit_mod_two_pow,small,decide_true,Bool.true_and,Nat.testBit_shiftRight] at eq
    rw [show 256*(i+1)+b = 256+(256*i+b) by omega,eq]
    exact ih (by omega)

def flat (inside flag : Nat) := decide ((flag ^^^ (flag >>> 1)) &&& inside = 0)

theorem flat_bit {n inside flag i b : Nat} (shape : periodic n (2^255-1) inside)
    (ok : flat inside flag) (hi : i<n) (hb : b<256) : flag.testBit (256*i+b) = flag.testBit (256*i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have small : b<255 := by omega
    have hbit := congrArg (fun z : Nat => z.testBit (256*i+b)) (of_decide_eq_true ok)
    have inBit := periodic_bit shape hi (b:=b) (by omega)
    simp only [Nat.testBit_two_pow_sub_one,small,decide_true] at inBit
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,inBit,
      Bool.and_true,Nat.zero_testBit] at hbit
    have eq : flag.testBit (1+(256*i+b)) = flag.testBit (256*i+b) := by
      cases ha : flag.testBit (256*i+b) <;> cases h : flag.testBit (1+(256*i+b)) <;> simp_all
    rw [show 256*i+(b+1) = 1+(256*i+b) by omega,eq,ih (by omega)]

structure Gate where
  offset : Nat
  fixed : Nat
  up : Nat
  down : Nat

def periodic_gate (n : Nat) (t : Swap) (g : Gate) : Bool :=
  decide (g.offset=t.offset) && periodic n t.fixed g.fixed &&
    periodic n t.up g.up && periodic n t.down g.down

def packedMove (g : Gate) (x : Nat) : Nat :=
  (x &&& g.fixed) ||| ((x &&& g.up) <<< g.offset) ||| ((x &&& g.down) >>> g.offset)

theorem packed_move_bit {n i b x : Nat} {t : Swap} {g : Gate}
    (periods : periodic_gate n t g) (hi : i<n) (hb : b<256)
    (h : (move t (slice x i)).testBit b = true) :
    (packedMove g x).testBit (256*i+b) = true := by
  simp only [periodic_gate,Bool.and_eq_true_iff,decide_eq_true_eq] at periods
  obtain ⟨⟨⟨offset,hfixed⟩,hup⟩,hdown⟩ := periods
  simp only [move,packedMove,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,offset] at h ⊢
  rcases h with (⟨hf,ft⟩ | ⟨le,hu,ut⟩) | ⟨hd,dt⟩
  · exact .inl (.inl ⟨slice_bit x i b hb ▸ hf,(periodic_bit hfixed hi hb).trans ft⟩)
  · have hs : b-t.offset<256 := by omega
    refine .inl (.inr ⟨by omega,?_,?_⟩)
    · rw [show 256*i+b-t.offset = 256*i+(b-t.offset) by omega,←slice_bit _ _ _ hs]
      exact hu
    · rw [show 256*i+b-t.offset = 256*i+(b-t.offset) by omega,periodic_bit hup hi hs]
      exact ut
  · have hs : t.offset+b<256 := by
      unfold slice at hd
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Nat.testBit_mod_two_pow .. ▸ hd)).1
    right
    rw [show t.offset+(256*i+b) = 256*i+(t.offset+b) by omega,
      ←slice_bit _ _ _ hs,periodic_bit hdown hi hs]
    exact ⟨hd,dt⟩

def conditionalMove (g : Gate) (flag x : Nat) := x ^^^ ((x ^^^ packedMove g x) &&& flag)

private theorem conditional_bit (g : Gate) (flag x j : Nat) :
    (conditionalMove g flag x).testBit j = if flag.testBit j then
      (packedMove g x).testBit j else x.testBit j := by
  simp only [conditionalMove,Nat.testBit_xor,Nat.testBit_and]
  cases flag.testBit j <;> cases x.testBit j <;> cases (packedMove g x).testBit j <;> rfl

theorem realizes_conditional {n inside sel i j x : Nat} {g : Gate} {t : Swap} {r : List Nat}
    (insideOK : periodic n (2^255-1) inside) (flatOK : flat inside sel) (hi : i<n)
    (index : j<31) (known : swaps[j]? = some t) (check : periodic_gate n t g)
    (r0 : Realizes r (slice x i)) : Realizes r (slice (conditionalMove g sel x) i) := by
  by_cases active : sel.testBit (256*i)
  · have base := realizes_action 1 (j+1) _ r0
    have q : j+1≠0 := by omega
    have rem : (j+1)%32 = j+1 := Nat.mod_eq_of_lt (by omega)
    simp only [action,q,ite_false,rem,Nat.add_sub_cancel,known] at base
    obtain ⟨e,cover⟩ := base
    refine ⟨e,?_⟩
    intro a ha
    obtain ⟨b,hb,he⟩ := cover a ha
    refine ⟨b,?_,he⟩
    rw [slice_bit _ _ _ b.isLt,conditional_bit,flat_bit insideOK flatOK hi b.isLt,ite_eq_left active]
    exact packed_move_bit check hi b.isLt hb
  · obtain ⟨e,cover⟩ := r0
    refine ⟨e,?_⟩
    intro a ha
    obtain ⟨b,hb,he⟩ := cover a ha
    refine ⟨b,?_,he⟩
    rw [slice_bit _ _ _ b.isLt,conditional_bit,flat_bit insideOK flatOK hi b.isLt,ite_eq_right active,
      ←slice_bit _ _ _ b.isLt]
    exact hb

#print axioms realizes_conditional

end ThreeProblems.FCExact.BulkBits

