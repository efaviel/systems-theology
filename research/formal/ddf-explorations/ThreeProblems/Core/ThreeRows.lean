import Core.SmallSourceColumns
import Core.SmallSourceMarked
import Core.TwoSource

/-! Reconstruction with few nonempty rows, including nested comparisons among
the rows. Finite candidate orders are not enumerated. -/

namespace ThreeProblems.Core.SmallSource

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ}
def allColumn {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I ≃ ↥(active r)) (y : Fin n) : Finset I := univ.filter (fun i => r (a i).1 y)

@[simp] theorem mem_allColumn {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I ≃ ↥(active r)) (y : Fin n) (i : I) : i∈allColumn r a y ↔ r (a i).1 y := by
  simp [allColumn]

theorem allColumn_card {I : Type} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I ≃ ↥(active r)) (y : Fin n) : (allColumn r a y).card=inDeg r y := by
  unfold inDeg
  apply Finset.card_bij (fun i _ => (a i).1)
  · intro i hi; simpa using (mem_allColumn _ _ _ _).mp hi
  · exact fun _ _ _ _ eq => a.injective (Subtype.ext eq)
  · intro z hz
    have rel := (mem_filter.mp hz).2
    let w : ↥(active r) := ⟨z,(active_iff _ _).2 ⟨y,rel⟩⟩
    exact ⟨a.symm w,by simpa [w] using rel,by simp [w]⟩

theorem raw_bins {I : Type} [Fintype I] {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (a : I ≃ ↥(active r)) (b : I ≃ ↥(active s)) (profile : degreeProfile r=degreeProfile s) (t : ℕ) :
    SparseColumns.bin (allColumn r a) t=SparseColumns.bin (allColumn s b) t := by
  obtain ⟨e,L⟩ := DeckLocal.Separation.degree_alignment r s profile
  unfold SparseColumns.bin SparseColumns.count
  apply Fintype.sum_equiv e
  intro z
  simp only [allColumn_card,(L z).2]

private theorem raw_degree {I : Type} [Fintype I] [DecidableEq I] (r : Fin n → Fin n → Prop)
    [DecidableRel r] (a : I ≃ ↥(active r)) (i : I) :
    SparseColumns.degree (allColumn r a) i = (outDeg r (a i).1 : ℤ) := by
  simp only [SparseColumns.degree,SparseColumns.count,mem_allColumn]
  rw [← Finset.sum_filter]
  simp [outDeg]

private theorem raw_mass {I : Type} [Fintype I] [DecidableEq I] (r : Fin n → Fin n → Prop)
    [DecidableRel r] (a : I ≃ ↥(active r)) (i : I) :
    SparseColumns.mass (allColumn r a) i = (weight r (a i).1 : ℤ) := by
  simp only [SparseColumns.mass,mem_allColumn,allColumn_card,weight,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r (a i).1 y <;> simp [h]

private theorem split_points (r : Fin n → Fin n → Prop) [DecidableRel r] (f : Fin n → ℤ) :
    (∑ z : ↥(active r), f z.1) + (∑ y : Passive r, f y.1) = ∑ x, f x := by
  classical
  have left : (∑ z : ↥(active r), f z.1) = ∑ z∈active r,f z := by
    rw [univ_eq_attach,sum_attach]
  have right : (∑ y : Passive r, f y.1) = ∑ z∈(active r)ᶜ,f z := by
    apply sum_bij (fun y _ => y.1)
    · exact fun y _ => mem_compl.mpr y.2
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · exact fun z hz => ⟨⟨z,mem_compl.mp hz⟩,mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  rw [left,right,Finset.sum_add_sum_compl]

/-- Full column counts plus an identification of the active subrelations
extend to a single, common bijection on the whole order. -/
theorem assemble_all {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : ↥(active r) ≃ ↥(active s))
    (inner : ∀ i j : ↥(active r), r i.1 j.1 ↔ s (e i).1 (e j).1)
    (fib : ∀ T, SparseColumns.fiber (allColumn r (Equiv.refl _)) T =
      SparseColumns.fiber (allColumn s e) T) :
    ∃ g : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (g x) (g y) := by
  let A := allColumn r (Equiv.refl _)
  let B := allColumn s e
  have roots (i : ↥(active r)) : B (e i).1 = A i.1 := by
    ext j
    simpa only [A,B,mem_allColumn,Equiv.refl_apply] using (inner j i).symm
  have pass (T : Finset ↥(active r)) :
      SparseColumns.fiber (fun y : Passive r => A y.1) T =
        SparseColumns.fiber (fun y : Passive s => B y.1) T := by
    let f (x : Fin n) : ℤ := @ite ℤ (A x=T) (Classical.propDecidable _) 1 0
    let g (x : Fin n) : ℤ := @ite ℤ (B x=T) (Classical.propDecidable _) 1 0
    have whole : ∑ x, f x = ∑ y, g y := fib T
    have part : (∑ i : ↥(active r), f i.1) = ∑ j : ↥(active s), g j.1 := by
      apply Fintype.sum_equiv e
      intro i
      by_cases eq : A i.1=T <;> simp [f,g,roots,eq]
    change ∑ y : Passive r,f y.1=∑ y : Passive s,g y.1
    have t := split_points r f
    have u := split_points s g
    omega
  obtain ⟨h,matchCol⟩ := SparseColumns.match_columns _ _ pass
  let L := Equiv.sumCompl (fun x => x∈active r)
  let M := Equiv.sumCompl (fun x => x∈active s)
  let g := (L.symm.trans (Equiv.sumCongr e h)).trans M
  have live (i : ↥(active r)) : g i.1=(e i).1 := by
    have z : L.symm i.1=Sum.inl i := L.symm_apply_eq.mpr rfl
    change M ((Equiv.sumCongr e h) (L.symm i.1))=_
    rw [z]; rfl
  have dead (i : Passive r) : g i.1=(h i).1 := by
    have z : L.symm i.1=Sum.inr i := L.symm_apply_eq.mpr rfl
    change M ((Equiv.sumCongr e h) (L.symm i.1))=_
    rw [z]; rfl
  refine ⟨g,fun x y => ?_⟩
  by_cases ax : x∈active r
  · let i : ↥(active r) := ⟨x,ax⟩
    by_cases ay : y∈active r
    · let j : ↥(active r) := ⟨y,ay⟩
      rw [show g x=(e i).1 from live i,show g y=(e j).1 from live j]
      exact inner i j
    · let j : Passive r := ⟨y,ay⟩
      have eq := congrArg (i∈·) (matchCol j)
      change (i∈allColumn s e (h j).1) = (i∈allColumn r (Equiv.refl _) j.1) at eq
      simp only [mem_allColumn,Equiv.refl_apply] at eq
      rw [show g x=(e i).1 from live i,show g y=(h j).1 from dead j]
      exact (iff_of_eq eq).symm
  · let i : Passive r := ⟨x,ax⟩
    have no : ¬s (g x) (g y) := by
      rw [show g x=(h i).1 from dead i]
      exact fun yes => (h i).2 ((active_iff _ _).2 ⟨_,yes⟩)
    exact iff_of_false (fun yes => ax ((active_iff _ _).2 ⟨_,yes⟩)) no

private theorem more_past (P : CausalSet (Fin n)) [DecidableRel P.before] {x y : Fin n}
    (h : P.before x y) : inDeg P.before x < inDeg P.before y := by
  unfold inDeg
  apply Finset.card_lt_card
  apply Finset.ssubset_iff.mpr
  refine ⟨x,by simpa using P.irrefl x,?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq|prior
  · simpa [eq] using h
  · exact mem_filter.mpr ⟨mem_univ _,P.trans (mem_filter.mp prior).2 h⟩

/-- A wrong internal comparison would require four distinct nonempty rows:
two different starts and their two different ends. -/
theorem three_internal (P : CausalSet (Fin n)) [DecidableRel P.before]
    (p : (active P.before).card≤3) (x y : ↥(active P.before)) :
    P.before x.1 y.1 ↔ 0<forward P.before x.1 ∧ inDeg P.before x.1 < inDeg P.before y.1 := by
  classical
  constructor
  · exact fun h => ⟨(forward_pos _ _).2 ⟨y.1,y.2,h⟩,more_past P h⟩
  · rintro ⟨pos,less⟩
    by_contra bad
    obtain ⟨z,zact,xz⟩ := (forward_pos _ _).1 pos
    have hin : 0 < inDeg P.before y.1 := by omega
    obtain ⟨w,prior⟩ := card_pos.mp hin
    have wy : P.before w y.1 := (mem_filter.mp prior).2
    have wact := (active_iff _ _).2 ⟨_,wy⟩
    have xy : x.1≠y.1 := fun eq => (lt_irrefl _ (eq ▸ less))
    have xw : x.1≠w := fun eq => bad (eq ▸ wy)
    have xz' : x.1≠z := fun eq => P.irrefl z (eq ▸ xz)
    have yz : y.1≠z := fun eq => bad (eq ▸ xz)
    have yw : y.1≠w := fun eq => P.irrefl w (eq ▸ wy)
    have zw : z≠w := fun eq => bad (P.trans xz (eq ▸ wy))
    have sub : ({x.1,y.1,z,w} : Finset (Fin n)) ⊆ active P.before := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact x.2
      · exact y.2
      · exact zact
      · exact wact
    have c := card_le_card sub
    have four : ({x.1,y.1,z,w} : Finset (Fin n)).card=4 := by simp [xy,xz',xw,yz,yw,zw]
    omega

/-- Every strict finite order with three nonempty outgoing rows is
reconstructed from seven-card data and the joint degree profile. -/
theorem three_rows (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before)
    (deck : SameDeck P.before Q.before k) (kn : k≤n)
    (three : (active P.before).card=3) (budget : 7≤k) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, P.before x y ↔ Q.before (e x) (e y) := by
  let I := ↥(active P.before)
  let a := Equiv.refl I
  obtain ⟨b,richEq⟩ := align_rich profile deck kn (by omega)
  have targetThree : (active Q.before).card=3 := (card_active profile).symm.trans three
  have internal (i j : I) : P.before i.1 j.1 ↔ Q.before (b i).1 (b j).1 := by
    have l := read_rich i (b i) (richEq i)
    have m := read_rich j (b j) (richEq j)
    rw [three_internal P three.le,three_internal Q targetThree.le,l.2.2.2,l.2.2.1,m.2.2.1]
  apply assemble_all b internal
  apply SparseColumns.fibers _ _ 2 (by decide) (by simpa [I] using three)
  · intro z
    let C := allColumn P.before a z
    change C.card=0 ∨ C.card=1 ∨ C.card=2 ∨ C.card=2+1
    have sz : Fintype.card I=3 := by simpa [I] using three
    have c : C.card≤3 := (Finset.card_le_univ C).trans sz.le
    omega
  · intro z
    let C := allColumn Q.before b z
    change C.card=0 ∨ C.card=1 ∨ C.card=2 ∨ C.card=2+1
    have sz : Fintype.card I=3 := by simpa [I] using three
    have c : C.card≤3 := (Finset.card_le_univ C).trans sz.le
    omega
  · exact raw_bins a b profile
  · intro i
    rw [raw_degree,raw_degree]
    exact_mod_cast (read_rich i (b i) (richEq i)).1
  · intro i
    rw [raw_mass,raw_mass]
    exact_mod_cast (read_rich i (b i) (richEq i)).2.1

/-- Every strict order with at most three nonempty outgoing rows is
recognized at seven cards. More generally the budget is two observations
per nonempty row plus the shared root. -/
theorem at_most_three (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before)
    (deck : SameDeck P.before Q.before k) (kn : k≤n)
    (p : (active P.before).card≤3) (budget : 1+2*(active P.before).card≤k) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, P.before x y ↔ Q.before (e x) (e y) := by
  by_cases three : (active P.before).card=3
  · exact three_rows P Q profile deck kn three (by omega)
  let I := ↥(active P.before)
  let a := Equiv.refl I
  obtain ⟨b,h⟩ := align_rich profile deck kn budget
  have smallQ : (active Q.before).card≤3 := (card_active profile).ge.trans p
  apply assemble_all b (fun i j => by
    have l := read_rich i (b i) (h i)
    have m := read_rich j (b j) (h j)
    rw [three_internal P p,three_internal Q smallQ,l.2.2.2,l.2.2.1,m.2.2.1])
  apply SparseColumns.two_or_fewer _ _ _ (raw_bins a b profile)
  · intro i
    rw [raw_degree,raw_degree]
    exact_mod_cast (read_rich i (b i) (h i)).1
  · simp [I]
    omega

#print axioms at_most_three
#print axioms assemble_all
#print axioms three_internal
#print axioms three_rows

end
end ThreeProblems.Core.SmallSource
