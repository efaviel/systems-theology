import FCExact.Catalogue

/-! A partial marked augmentation can already exceed a minimum-degree bound. -/

namespace ThreeProblems.FCExact.SmallDegree

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def exceeds : Nat → Nat → Bool
  | 0,x => x != 0
  | k+1,x => x != 0 && exceeds k (x % 2^x.log2)

private theorem high_bit_lt {x i n : Nat} (bound : x < 2^n) (h : x.testBit i = true) : i < n := by
  by_contra! hi
  rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) hi))] at h
  contradiction

theorem exceeds_sound {k x : Nat} {A : Family (Fin 8)} (bound : x < 2^256)
    (included : ∀ i : Fin 256, x.testBit i.val = true → maskSet 8 i.val ∈ A)
    (h : exceeds k x) : k < A.card := by
  induction k generalizing x A with
  | zero =>
    have nz : x ≠ 0 := by simpa [exceeds] using h
    have high := Nat.testBit_log2 nz
    exact Finset.card_pos.mpr ⟨_,included ⟨_,high_bit_lt bound high⟩ high⟩
  | succ k ih =>
    obtain ⟨nz,rest⟩ := Bool.and_eq_true_iff.mp h
    have high := Nat.testBit_log2 (show x ≠ 0 by simpa using nz)
    have hr := high_bit_lt bound high
    let r : Fin 256 := ⟨x.log2,hr⟩
    let b := maskSet 8 r.val
    have hb : b ∈ A := included r high
    have hlow : x % 2^x.log2 < 2^x.log2 := Nat.mod_lt _ (by positivity)
    have hk := ih (A:=A.erase b) (hlow.trans_le (Nat.pow_le_pow_right (by decide) hr.le)) (by
      intro i hi
      have hbit := Bool.and_eq_true_iff.mp (Nat.testBit_mod_two_pow .. ▸ hi)
      refine Finset.mem_erase.mpr ⟨?_,included i hbit.2⟩
      intro he
      have equal : i = r := (maskSet_bijective 8).injective he
      exact (ne_of_lt (of_decide_eq_true hbit.1)) (congrArg Fin.val equal)) rest
    rw [Finset.card_erase_of_mem hb] at hk
    omega

def selectors : Array Nat := #[0x5555555555555555555555555555555555555555555555555555555555555555,0x3333333333333333333333333333333333333333333333333333333333333333,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0xffffffffffffffff0000000000000000ffffffffffffffff,0xffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def selector (j : Fin 16) := (selectors[j.val]?).getD 0

theorem select_bits : ∀ (j : Fin 16) (a : Fin 256),
    (selector j).testBit a.val =
      (if j.val < 8 then !(a.val.testBit (j.val%8)) else a.val.testBit (j.val%8)) := by
  decide +kernel

theorem select_bound : ∀ j : Fin 16, selector j < 2^256 := by decide +kernel

def boundTest (source m d : Nat) (j : Fin 16) : Bool :=
  exceeds (if j.val < 8 then m-d else 4*m-7*d) (source &&& selector j)

theorem upper_degree {H : Family (Fin 8)} {m d : Nat} (uniform : FourUniform H)
    (size : H.card = m) (low : ∀ i, d ≤ vertexDegree H i) (i : Fin 8) :
    vertexDegree H i ≤ 4*m-7*d := by
  let S := (Finset.univ : Finset (Fin 8)).erase i
  have cnt : S.card = 7 := by simp [S]
  have h := Finset.sum_le_sum (s:=S) (g:=vertexDegree H) (fun j _ => low j)
  have hrs : 7*d ≤ ∑ j ∈ S, vertexDegree H j := by simpa [cnt] using h
  have comp := Finset.sum_erase_add (f:=vertexDegree H) (Finset.univ : Finset (Fin 8)) (Finset.mem_univ i)
  have rhs := (fourUniform_degree_sum_and_min_degree H uniform).1
  change (∑ j ∈ S, vertexDegree H j) + vertexDegree H i = _ at comp
  omega

theorem boundTest_false {source m d : Nat} {H : Family (Fin 8)} (size : H.card = m)
    (low : ∀ i, d ≤ vertexDegree H i) (high : ∀ i, vertexDegree H i ≤ 4*m-7*d)
    (provided : ∀ b : Fin 256, source.testBit b.val = true → maskSet 8 b.val ∈ H)
    (j : Fin 16) (h : boundTest source m d j) : False := by
  let v : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have hb := Nat.lt_of_le_of_lt (Nat.and_le_right (n:=source)) (select_bound j)
  by_cases hj : j.val<8
  · have forbidden := exceeds_sound (A:=H.filter (v ∉ ·)) hb (by
      intro i hi
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ hi)
      refine Finset.mem_filter.mpr ⟨provided i ha,?_⟩
      rw [select_bits,ite_eq_left hj] at hb
      simpa [v] using hb) (show exceeds (m-d) (source &&& selector j) by simpa [boundTest,hj] using h)
    have hl := low v
    have hc := Finset.card_filter_add_card_filter_not (s:=H) (fun s => v ∈ s)
    change d ≤ (H.filter (v ∈ ·)).card at hl
    omega
  · have forbidden := exceeds_sound (A:=H.filter (v ∈ ·)) hb (by
      intro i hi
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ hi)
      refine Finset.mem_filter.mpr ⟨provided i ha,?_⟩
      rw [select_bits,ite_eq_right hj] at hb
      simpa [v] using hb) (show exceeds (4*m-7*d) (source &&& selector j) by simpa [boundTest,hj] using h)
    exact forbidden.not_ge (high v)

#print axioms boundTest_false

end ThreeProblems.FCExact.SmallDegree

