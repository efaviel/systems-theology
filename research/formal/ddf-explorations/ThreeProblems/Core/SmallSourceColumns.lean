import Core.SmallSourceMoments
import Core.SparseColumns

/-! Reconstruction of height-two relations whose nonempty rows form a
small part. The singletons and co-singletons among the incoming neighbor
sets are recovered with their multiplicities. -/

namespace ThreeProblems.Core.SmallSource

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ}
abbrev Passive (r : Fin n → Fin n → Prop) [DecidableRel r] := {x // x∉active r}
def HeightTwo (r : Fin n → Fin n → Prop) [DecidableRel r] : Prop := ∀ x y, r x y → y∉active r

private theorem transfer_height {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (hr : HeightTwo r) : HeightTwo s := by
  obtain ⟨e,labels⟩ := DeckLocal.Separation.degree_alignment r s profile
  intro x y hxy live
  obtain ⟨z,rfl⟩ := e.surjective y
  have hin : 0 < inDeg s (e z) := Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  rw [(labels z).2] at hin
  obtain ⟨w,hw⟩ := card_pos.mp hin
  apply hr w z (mem_filter.mp hw).2
  simpa [active,(labels z).1] using live

def column {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (e : I ≃ ↥(active r)) (y : Passive r) : Finset I := univ.filter (fun i => r (e i).1 y.1)

@[simp] theorem mem_column {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (e : I ≃ ↥(active r)) (y : Passive r) (i : I) : i∈column r e y ↔ r (e i).1 y.1 := by
  simp [column]

theorem column_card {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (e : I ≃ ↥(active r)) (y : Passive r) : (column r e y).card = inDeg r y.1 := by
  unfold inDeg
  apply Finset.card_bij (fun i _ => (e i).1)
  · intro i hi
    simpa using (mem_column _ _ _ _).mp hi
  · exact fun _ _ _ _ eq => e.injective (Subtype.ext eq)
  · intro z hz
    have h := (mem_filter.mp hz).2
    let a : ↥(active r) := ⟨z,(active_iff _ _).2 ⟨y.1,h⟩⟩
    exact ⟨e.symm a,by simpa [a] using h,by simp [a]⟩

private theorem passive_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (f : Fin n → ℤ)
    (zero : ∀ x∈active r,f x=0) : ∑ y : Passive r, f y.1 = ∑ y, f y := by
  let S := univ.filter fun z => z∉active r
  calc
    _ = ∑ z∈S, f z := by
      apply Finset.sum_bij (fun x _ => x.1)
      · exact fun x _ => mem_filter.mpr ⟨mem_univ _,x.2⟩
      · exact fun _ _ _ _ eq => Subtype.ext eq
      · intro z hz
        exact ⟨⟨z,(mem_filter.mp hz).2⟩,mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    _ = _ := by
      apply Finset.sum_subset (subset_univ _)
      intro z _ hz
      apply zero z
      by_contra outside
      exact hz (mem_filter.mpr ⟨mem_univ _,outside⟩)

private theorem degree_column {I : Type} [Fintype I] [DecidableEq I]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (e : I ≃ ↥(active r))
    (h : HeightTwo r) (i : I) : SparseColumns.degree (column r e) i = (outDeg r (e i).1:ℤ) := by
  simp only [SparseColumns.degree,SparseColumns.count,mem_column]
  have cut := passive_sum r (fun z => if r (e i).1 z then (1:ℤ) else 0) (fun z hz => by
    have no : ¬r (e i).1 z := fun yes => h _ _ yes hz
    simp [no])
  rw [cut]
  rw [← Finset.sum_filter]
  simp [outDeg]

private theorem mass_column {I : Type} [Fintype I] [DecidableEq I]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (e : I ≃ ↥(active r))
    (h : HeightTwo r) (i : I) : SparseColumns.mass (column r e) i = (weight r (e i).1:ℤ) := by
  simp only [SparseColumns.mass,mem_column,column_card]
  have cut := passive_sum r (fun z => if r (e i).1 z then (inDeg r z:ℤ) else 0) (fun z hz => by
    have no : ¬r (e i).1 z := fun yes => h _ _ yes hz
    simp [no])
  rw [cut]
  simp only [weight,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : r (e i).1 z <;> simp [hz]

private theorem bins_match {I : Type} [Fintype I] {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (a : I ≃ ↥(active r)) (b : I ≃ ↥(active s))
    (profile : degreeProfile r=degreeProfile s) (v : ℕ) :
    SparseColumns.bin (column r a) v = SparseColumns.bin (column s b) v := by
  obtain ⟨e,L⟩ := DeckLocal.Separation.degree_alignment r s profile
  let f : Passive r ≃ Passive s := e.subtypeEquiv (fun z => by simp [active,(L z).1])
  unfold SparseColumns.bin SparseColumns.count
  apply Fintype.sum_equiv f
  intro x
  simp only [column_card]
  change (if inDeg r x.1=v then (1:ℤ) else 0) = (if inDeg s (e x.1)=v then 1 else 0)
  rw [(L _).2]

private theorem assemble {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : ↥(active r) ≃ ↥(active s)) (f : Passive r ≃ Passive s)
    (hr : HeightTwo r) (hs : HeightTwo s)
    (same : ∀ y, column s e (f y)=column r (Equiv.refl _) y) :
    ∃ g : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (g x) (g y) := by
  let L := Equiv.sumCompl (fun x => x∈active r)
  let M := Equiv.sumCompl (fun x => x∈active s)
  let g := (L.symm.trans (Equiv.sumCongr e f)).trans M
  have live (x : ↥(active r)) : g x.1=(e x).1 := by
    have hl : L.symm x.1 = Sum.inl x := L.symm_apply_eq.mpr rfl
    change M ((Equiv.sumCongr e f) (L.symm x.1)) = _
    rw [hl]; rfl
  have dead (y : Passive r) : g y.1=(f y).1 := by
    have hl : L.symm y.1 = Sum.inr y := L.symm_apply_eq.mpr rfl
    change M ((Equiv.sumCongr e f) (L.symm y.1)) = _
    rw [hl]; rfl
  refine ⟨g,fun x y => ?_⟩
  by_cases ax : x∈active r
  · let i : ↥(active r) := ⟨x,ax⟩
    by_cases ay : y∈active r
    · let j : ↥(active r) := ⟨y,ay⟩
      have ns : ¬ s (g x) (g y) := by
        rw [show g y = (e j).1 from live j]
        exact fun h => hs _ _ h (e j).2
      exact iff_of_false (fun h => hr _ _ h ay) ns
    · let j : Passive r := ⟨y,ay⟩
      have e1 := congrArg (i∈·) (same j)
      simp only [mem_column,Equiv.refl_apply] at e1
      rw [show g x=(e i).1 from live i,show g y=(f j).1 from dead j]
      exact (iff_of_eq e1).symm
  · let i : Passive r := ⟨x,ax⟩
    have ns : ¬ s (g x) (g y) := by
      rw [show g x=(f i).1 from dead i]
      exact fun h => (f i).2 ((active_iff _ _).2 ⟨_,h⟩)
    exact iff_of_false (fun h => ax ((active_iff _ _).2 ⟨_,h⟩)) ns

/-- For p≥3 nonempty rows, degree data and the (2p+1)-deck reconstruct
every height-two source with incoming sizes 0,1,p-1,p. The competitor is
arbitrary, and the same conclusion holds for larger decks. -/
theorem reconstruct {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (deck : SameDeck r s k) (hk : k≤n)
    (hr : HeightTwo r) (j : ℕ) (hj : 2≤j) (size : (active r).card=j+1)
    (sparse : ∀ y, inDeg r y=0 ∨ inDeg r y=1 ∨ inDeg r y=j ∨ inDeg r y=j+1)
    (budget : 1+2*(active r).card ≤ k) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  let I := ↥(active r)
  let a := Equiv.refl I
  have hs := transfer_height profile hr
  obtain ⟨b,matched⟩ := align profile deck hk budget
  obtain ⟨raw,L⟩ := DeckLocal.Separation.degree_alignment r s profile
  have sparse2 (y : Fin n) : inDeg s y=0 ∨ inDeg s y=1 ∨ inDeg s y=j ∨ inDeg s y=j+1 := by
    obtain ⟨z,rfl⟩ := raw.surjective y
    simpa only [(L z).2] using sparse z
  obtain ⟨f,hf⟩ := SparseColumns.match_columns (column r a) (column s b)
    (SparseColumns.fibers (column r a) (column s b) j hj (by simpa [I] using size)
      (fun y => by simpa only [column_card] using sparse y.1)
      (fun y => by simpa only [column_card] using sparse2 y.1)
      (bins_match a b profile)
      (fun i => by rw [degree_column r a hr,degree_column s b hs]; exact_mod_cast (matched i).1)
      (fun i => by rw [mass_column r a hr,mass_column s b hs]; exact_mod_cast (matched i).2))
  exact assemble b f hr hs hf

/-- On three nonempty rows every column is automatically of an allowed size. -/
theorem three {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (deck : SameDeck r s k) (hk : k≤n)
    (hr : HeightTwo r) (size : (active r).card=3) (budget : 7≤k) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  apply reconstruct profile deck hk hr 2 (by decide) size _ (by omega)
  intro y
  have sub : (univ.filter (fun x => r x y)) ⊆ active r := by
    intro x hx
    exact (active_iff _ _).2 ⟨_,(mem_filter.mp hx).2⟩
  have b : inDeg r y ≤ 3 := (card_le_card sub).trans size.le
  omega

#print axioms reconstruct
#print axioms three

end
end ThreeProblems.Core.SmallSource
