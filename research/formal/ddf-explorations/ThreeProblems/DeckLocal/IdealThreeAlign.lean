import DeckLocal.IdealThreeScan

/-! Restrict the rooted statistics to the exceptional columns by canceling
the ordinary columns that are fixed by the indexed degree margins. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {C : Finset (Fin n)}

theorem RegionAligned.codes (h : RegionAligned r s C) (x : Fin n) : rowCode r x=rowCode s x :=
  congrArg (tagCode n) (show Height.label r x=Height.label s x from Prod.ext (h.out_eq x) (h.in_eq x))

theorem RegionAligned.permute_scans (h : RegionAligned r s C)
    (mom : ∀ j≤C.card,(∑ x,scanTag r x^j)=∑ x,scanTag s x^j) :
    ∃ p : Equiv.Perm (Fin n),(∀ x,x∉C → p x=x) ∧ (∀ x,x∈C → p x∈C) ∧ ∀ x,scanTag r x=scanTag s (p x) := by
  classical
  have fixed {x : Fin n} (hx : x∉C) : scanTag r x = scanTag s x := by
    simp only [scanTag,scan,h.codes,h.fixed _ _ hx]
  let a (v : C) := scanTag r v.1
  let b (v : C) := scanTag s v.1
  have eqn := CoreBound.multiset_eq_of_powers a b rfl (by
    intro j hj
    have full := mom j (by simpa using hj)
    have split (F : Fin n → ℕ) : (∑ x,F x)=(∑ x∈univ\C,F x)+∑ x∈C,F x := (sum_sdiff (subset_univ C)).symm
    rw [split,split (fun x => scanTag s x^j)] at full
    have rest : (∑ x∈univ\C,scanTag r x^j)=∑ x∈univ\C,scanTag s x^j :=
      sum_congr rfl (fun x hx => congrArg (·^j) (fixed (mem_sdiff.mp hx).2))
    rw [rest] at full
    change (∑ x : C,(scanTag r x.1)^j)=∑ x : C,(scanTag s x.1)^j
    rw [univ_eq_attach C,Finset.sum_attach C (fun x => (scanTag r x)^j),Finset.sum_attach C (fun x => (scanTag s x)^j)]
    exact Nat.add_left_cancel full)
  have cards (t : ℕ) : Fintype.card {x // a x=t}=Fintype.card {x // b x=t} := by
    have same := congrArg (Multiset.count t) eqn
    change ((univ : Finset C).val.map a).count t=((univ : Finset C).val.map b).count t at same
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at same
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using same
  let pieces t := Fintype.equivOfCardEq (cards t)
  let m : Equiv.Perm (↥C) := Equiv.ofFiberEquiv pieces
  let p := m.subtypeCongr (Equiv.refl {x // x∉C})
  have inside {x : Fin n} (mem : x∈C) : p x=(m ⟨x,mem⟩).1 := Equiv.Perm.subtypeCongr.left_apply m _ mem
  have out (x : Fin n) (miss : x∉C) : p x=x := Equiv.Perm.subtypeCongr.right_apply m _ miss
  refine ⟨p,out,fun x hx => inside hx ▸ (m ⟨x,hx⟩).2,?_⟩
  intro x
  by_cases hx : x∈C
  · rw [inside hx]
    exact (Equiv.ofFiberEquiv_map pieces ⟨x,hx⟩).symm
  · rw [out x hx]
    exact fixed hx

theorem future_eq_on_columns (C : Finset (Fin n)) (ordinary : ∀ z,z∉C → ComparableIdeal r z)
    (anti : ∀ x∈C,∀ z∈C,¬r x z) {x y : Fin n} (xc : x∈C) (_yc : y∈C)
    (deg : outDeg r x=outDeg r y) : ∀ z,r x z ↔ r y z := by
  classical
  let A := univ.filter (r x)
  let B := univ.filter (r y)
  have counts : A.card=B.card := deg
  have all : A=B := by
    by_contra diff
    have xy : ¬ A⊆B := fun h => diff (eq_of_subset_of_card_le h counts.ge)
    have yx : ¬ B⊆A := fun h => diff (eq_of_subset_of_card_le h counts.le).symm
    obtain ⟨a,aa,ab⟩ := Finset.not_subset.mp xy
    obtain ⟨b,bb,ba⟩ := Finset.not_subset.mp yx
    have xa : r x a := (mem_filter.mp aa).2
    have yb : r y b := (mem_filter.mp bb).2
    have ay : ¬r y a := fun g => ab (mem_filter.mpr ⟨mem_univ _,g⟩)
    have bx : ¬r x b := fun g => ba (mem_filter.mpr ⟨mem_univ _,g⟩)
    rcases ordinary a (fun ac => anti x xc a ac xa) b with bA|aB
    · exact ay (bA y yb)
    · exact bx (aB x xa)
  intro z
  have m : z∈A ↔ z∈B := all ▸ Iff.rfl
  simpa [A,B] using m

#print axioms RegionAligned.permute_scans
end DeckLocal.Ideal

