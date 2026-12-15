module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelFrame

/-!
# Failure of uniform stability at the row threshold

Two normalized measurements use opposite parity classes. At every positive
accuracy both still identify states, yet their full laws can be disjoint.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
namespace Limit
variable {r k : ℕ}

abbrev Word (k : ℕ) := Finset (Fin (k+1))

def side (k b : ℕ) := (univ : Finset (Word k)).filter fun w => w.card % 2 = b

def flip (i : Fin (k+1)) (w : Word k) := if i ∈ w then w.erase i else insert i w

theorem flip_twice (i : Fin (k+1)) (w : Word k) : flip i (flip i w) = w := by
  by_cases h : i ∈ w <;> simp [flip,h]

theorem flip_bit (i : Fin (k+1)) (w : Word k) :
    (flip i w).card % 2 + w.card % 2 = 1 := by
  unfold flip
  split
  next h =>
    have := card_erase_add_one h
    omega
  next h => rw [card_insert_of_notMem h]; omega

theorem exchange (T A : Word k) (ht : T.card ≤ k) :
    ((side k 0).filter fun w => w ∩ T = A).card =
    ((side k 1).filter fun w => w ∩ T = A).card := by
  obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Word k).card by simpa using Nat.lt_succ_of_le ht)
  have e (w : Word k) : flip i w ∩ T = w ∩ T := by
    ext j
    by_cases h : j = i
    · simp [h,out]
    · unfold flip; split <;> simp [h]
  apply card_nbij' (flip i) (flip i)
  · intro w h
    simp only [Finset.mem_coe,side,mem_filter,mem_univ,true_and,e] at h ⊢
    exact ⟨by have := flip_bit i w; omega,h.2⟩
  · intro w h
    simp only [Finset.mem_coe,side,mem_filter,mem_univ,true_and,e] at h ⊢
    exact ⟨by have := flip_bit i w; omega,h.2⟩
  · exact fun w _ => flip_twice i w
  · exact fun w _ => flip_twice i w

theorem cards (k : ℕ) : (side k 0).card = 2^k ∧ (side k 1).card = 2^k := by
  have e := exchange (k:=k) ∅ ∅ (Nat.zero_le _)
  simp only [inter_empty,filter_true] at e
  have sum := card_filter_add_card_filter_not (s := (univ : Finset (Word k)))
    (fun w => w.card % 2 = 0)
  have odd : (univ.filter fun w : Word k => ¬w.card % 2 = 0) = side k 1 := by
    ext; simp [side]
  rw [odd,card_univ,Fintype.card_finset,Fintype.card_fin,pow_succ] at sum
  change (side k 0).card + _ = _ at sum
  omega

variable {b : ℕ} (e : Index r k ≃ ↥(side k b))

theorem matched (T A : Word k) :
    (univ.filter fun a => (e a).val ∩ T = A).card =
    ((side k b).filter fun w => w ∩ T = A).card := by
  rw [card_filter,card_filter,← sum_attach (side k b),← univ_eq_attach]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def device (z : Word k) (ε : ℝ) : Table (Fin (k+1)) (Rows r k) (E r k ε) :=
  ⟨Sum.elim (fun a => (e a).val) (fun _ => z),amp⟩

theorem complete (z : Word k) (ε : ℝ) : Table.Complete (E := ↥(E r k ε)) (device e z ε) := by
  intro y
  simpa only [Table.mass,Table.bucket,inter_empty,filter_true,device] using tight y

theorem evaluate (z : Word k) (ε : ℝ) (x : Vec r) (T A : Word k) :
    (device e z ε).mass T A (input k x) =
    (∑ a : Index r k with (e a).val ∩ T = A, Complex.normSq (raw ε (.inl a) x)) +
      if z ∩ T = A then loss x else 0 := by
  rw [Table.mass,Table.bucket,sum_filter,Fintype.sum_sum_type,sum_filter]
  congr 1
  · change (∑ a : Fin r, if z ∩ T = A then Complex.normSq (residual a x) else 0) = _
    by_cases h : z ∩ T = A <;> simp [h,loss]

theorem alone (z : Word k) (ε : ℝ) (x : Vec r) (a : Pair r) :
    (device e z ε).mass univ (e (.inl a)).val (input k x) =
      ε^2 * q a x + if z = (e (.inl a)).val then loss x else 0 := by
  rw [evaluate,inter_univ]
  have eq : (univ.filter fun v => (e v).val ∩ univ = (e (.inl a)).val) = {Sum.inl a} := by
    ext v
    simp
  rw [eq,sum_singleton]
  simp [raw,pick,q,Complex.normSq_mul,Complex.normSq_ofReal,sq]

theorem ic (z : Word k) {ε : ℝ} (he : 0 < ε)
    (dest : Pair r) (hd : dest.2 < dest.1)
    (hit : ∀ a, z = (e (.inl a)).val → a = dest) :
    (device e z ε).IndependentWords ((r+1)^2) := by
  let j : Fin ((r+1)^2) ≃ Pair r := Fintype.equivOfCardEq (by simp [Pair,sq])
  refine ⟨fun i => (e (.inl (j i))).val, ?_⟩
  intro c rel
  let f (a : Pair r) := c (j.symm a)
  let u : ℝ := if z = (e (.inl dest)).val then 1 else 0
  have goal (x : Vec r) : ∑ a, f a * q a x + f dest * (u / ε^2) * loss x = 0 := by
    have l := rel (input k x)
    have eq := Fintype.sum_equiv j (fun i => c i *
      (device e z ε).mass univ (e (.inl (j i))).val (input k x))
      (fun a => f a * (device e z ε).mass univ (e (.inl a)).val (input k x))
      (fun i => by simp [f])
    rw [eq] at l
    simp only [alone,mul_add,sum_add_distrib] at l
    rw [add_comm,sum_eq_single dest] at l
    · have h (a : Pair r) : f a * (ε^2 * q a x) = ε^2 * (f a * q a x) := by ring
      simp_rw [h,← mul_sum] at l
      have d : (if z = (e (.inl dest)).val then loss x else 0) = u * loss x := by
        unfold u; split <;> simp
      rw [d] at l
      field_simp
      linarith
    · intro a _ ne
      rw [ite_eq_right (mt (hit a) ne),mul_zero]
    · simp
  intro i
  simpa [f] using independent f _ dest hd goal (j i)

theorem near_panel (z : Word k) {ε : ℝ} (he : 0 < ε)
    (T A : Word k) (x : Vec r) :
    |(device e z ε).mass T A (input k x) -
     ((((side k b).filter fun w => w ∩ T = A).card : ℝ) * Complex.normSq ((ε : ℂ) * x 0) +
      if z ∩ T = A then loss x else 0)| ≤
      Fintype.card (Index r k) * (4 * ε * ‖input (ε:=ε) k x‖^2) := by
  rw [evaluate,add_sub_add_right_eq_sub,← matched e,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun a _ => near he x a)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

variable (p : Index r k ≃ ↥(side k 0)) (n : Index r k ≃ ↥(side k 1))

theorem close (z : Word k) {ε : ℝ} (he : 0 < ε) (size : (r+1)^2 ≤ 2^k) :
    Table.Close (E := ↥(E r k ε)) (device p z ε) (device n z ε) k (8 * (2:ℝ)^k * ε) := by
  intro T ht A _ y
  obtain ⟨x,hx⟩ := y.property
  have e : y = input k x := Subtype.ext hx.symm
  rw [e,Table.gap]
  have l := abs_le.mp (near_panel p z he T A x)
  have m := abs_le.mp (near_panel n z he T A x)
  rw [exchange T A ht.le,idx size,Nat.cast_pow,Nat.cast_ofNat] at l
  rw [idx size,Nat.cast_pow,Nat.cast_ofNat] at m
  rw [abs_le]
  constructor <;> linarith

theorem flat (z : Word k) (ε : ℝ) (A : Word k) :
    (device e z ε).mass univ A (input k (fun _ => 1)) =
      if A ∈ side k b then ε^2 else 0 := by
  rw [evaluate]
  have l : loss (fun _ => 1 : Vec r) = 0 := by simp [loss,residual]
  rw [l,ite_self,add_zero]
  by_cases h : A ∈ side k b
  · obtain ⟨a,ha⟩ := e.surjective ⟨A,h⟩
    have eq : (univ.filter fun v => (e v).val ∩ univ = A) = {a} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,inter_univ,mem_singleton]
      exact ⟨fun u => e.injective ((Subtype.ext u).trans ha.symm),
        fun r => by rw [r,ha]⟩
    rw [eq,sum_singleton,ite_eq_left h]
    simp [raw,constant,Complex.normSq_ofReal,sq]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro v hv
    have a := (mem_filter.mp hv).2
    rw [inter_univ] at a
    exact (h (a ▸ (e v).property)).elim

theorem total_flat (size : (r+1)^2 ≤ 2^k) (ε : ℝ) :
    ‖input (ε:=ε) k (fun _ => 1 : Vec r)‖^2 = (2:ℝ)^k * ε^2 := by
  rw [← tight,Fintype.sum_sum_type]
  have z (a : Index r k) :
      Complex.normSq (amp (.inl a) (input (ε:=ε) k (fun _ => 1))) = ε^2 := by
    change Complex.normSq ((ε : ℂ) * seed (pick a) (fun _ => 1)) = _
    simp [constant,Complex.normSq_ofReal,sq]
  have m (a : Fin r) :
      Complex.normSq (amp (.inr a) (input (r:=r) (ε:=ε) k (fun _ => 1))) = 0 := by
    change Complex.normSq ((1:ℂ) - 1) = 0
    simp
  simp [z,m,idx size]

/-- Instability at exactly d + 2^k - 1 available rows (d = r+1).
Every panel can agree to any requested accuracy, even though the full laws
of the two complete, IC tables are disjoint on a nonzero common input. -/
theorem instability (hr : 0 < r) (size : (r+1)^2 ≤ 2^k) {δ : ℝ} (hd : 0 < δ) :
    Fintype.card (Rows r k) = 2^k + r ∧
    ∃ ε : ℝ, 0 < ε ∧ finrank ℂ (E r k ε) = r+1 ∧
      ∃ M N : Table (Fin (k+1)) (Rows r k) (E r k ε),
        Table.Complete (E := ↥(E r k ε)) M ∧ Table.Complete (E := ↥(E r k ε)) N ∧
        M.IndependentWords ((r+1)^2) ∧ N.IndependentWords ((r+1)^2) ∧
        Table.Close (E := ↥(E r k ε)) M N k δ ∧
        ∃ y : E r k ε, y ≠ 0 ∧
          (∀ w, M.mass univ w y = 0 ∨ N.mass univ w y = 0) ∧
          (2:ℝ)^k * M.gap N univ ∅ y = ‖y‖^2 := by
  let p : Index r k ≃ ↥(side k 0) :=
    Fintype.equivOfCardEq (by rw [idx size,Fintype.card_coe,(cards k).1])
  let n : Index r k ≃ ↥(side k 1) :=
    Fintype.equivOfCardEq (by rw [idx size,Fintype.card_coe,(cards k).2])
  let dest : Pair r := (⟨1,by omega⟩,0)
  have lt : dest.2 < dest.1 := by
    change (0 : Fin (r+1)) < ⟨1,by omega⟩
    exact Fin.mk_lt_mk.mpr Nat.zero_lt_one
  let z := (p (.inl dest)).val
  let ε := δ / (8 * (2:ℝ)^k)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨by simp only [Rows,Fintype.card_sum,idx size,Fintype.card_fin], ε,he,dim r k he,
    device p z ε,device n z ε,complete p z ε,complete n z ε,ic _ _ he dest lt ?_,ic _ _ he dest lt ?_,
    ?_,input k (fun _ => 1),?_,?_,?_⟩
  · intro a h
    exact (Sum.inl.inj (p.injective (Subtype.ext h))).symm
  · intro a h
    have m := (p (.inl dest)).property
    change z ∈ side k 0 at m
    rw [h] at m
    have l := (n (.inl a)).property
    simp only [side,mem_filter,mem_univ,true_and] at m l
    omega
  · have e := close p n z he size
    rw [show 8 * (2:ℝ)^k * ε = δ by unfold ε; field_simp] at e
    exact e
  · intro y
    have eq := total_flat size ε
    rw [y,norm_zero,zero_pow (by decide : 2 ≠ 0)] at eq
    exact (show 0 < (2:ℝ)^k * ε^2 by positivity).ne eq
  · intro w
    rw [flat,flat]
    by_cases h : w.card % 2 = 0
    · right; simp [side,h]
    · left; simp [side,h]
  · rw [Table.gap,flat,flat,total_flat size]
    simp [side]
end Limit
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
