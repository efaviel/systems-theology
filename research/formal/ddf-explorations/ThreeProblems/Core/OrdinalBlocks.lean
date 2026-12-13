import DeckLocal.ComponentsOrdinalEnd
import DeckLocal.SeparationMoments

/-! Oriented sums of incomparability-connected blocks. Each marked
induced embedding into an ordinal sum belongs to a single block. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset DeckLocal.Components Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open scoped Classical
noncomputable section

variable {V W J I : Type} [Fintype V] [LinearOrder J]

abbrev Cell (c : V → J) (j : J) := {x // c x = j}
abbrev localRel (r : V → V → Prop) (c : V → J) (j : J) : Cell c j → Cell c j → Prop :=
  fun x y => r x.1 y.1

/-- The assigned indices describe an ordinal sum in increasing order. -/
def Ordered (r : V → V → Prop) (c : V → J) : Prop :=
  ∀ x y, c x < c y → r x y ∧ ¬r y x

abbrev lowerCount (c : V → J) (j : J) := (univ.filter fun x => c x < j).card
abbrev upperCount (c : V → J) (j : J) := (univ.filter fun x => j < c x).card

theorem ordered_pull {r s : V → V → Prop} [DecidableRel r] [DecidableRel s] {c : V → J}
    (ord : Ordered r c) (out : ∀ x,outDeg s x = outDeg r x)
    (inn : ∀ x,inDeg s x = inDeg r x) : Ordered s c := by
  intro x y xy
  let T := {z | c z ≤ c x}
  have h : matchesCut True False r T := by
    intro u hu v hv
    have lt : c u < c v := lt_of_le_of_lt hu (lt_of_not_ge hv)
    exact ⟨iff_true_intro (ord _ _ lt).1,iff_false_intro (ord _ _ lt).2⟩
  have hit := ordinal_cut_forced h out inn x (show x∈T from le_rfl) y (not_le_of_gt xy)
  exact ⟨hit.1.mpr trivial,hit.2.mp⟩

theorem margins {r : V → V → Prop} [DecidableRel r] {c : V → J}
    (ord : Ordered r c) {j : J} (x : Cell c j) :
    outDeg r x.1 = outDeg (localRel r c j) x + upperCount c j ∧
    inDeg r x.1 = inDeg (localRel r c j) x + lowerCount c j := by
  classical
  let S := univ.filter (fun v => c v = j)
  have split (p : V → Prop) [DecidablePred p] (t : V → Prop) [DecidablePred t]
      (off : ∀ v, c v ≠ j → (p v ↔ t v)) (outside : ∀ v,t v → c v ≠ j) :
      (univ.filter p).card = (univ.filter (fun y : Cell c j => p y.1)).card + (univ.filter t).card := by
    let inside := S.filter p
    have card : inside.card=(univ.filter (fun y : Cell c j => p y.1)).card := by
      symm
      apply card_bij (fun (a : Cell c j) _ => a.1)
      · intro a ha; simpa [inside,S,a.2] using (mem_filter.mp ha).2
      · intro a _ b _ eq; exact Subtype.ext eq
      · intro v hv
        obtain ⟨mem,pv⟩ := mem_filter.mp hv
        have cv := (mem_filter.mp mem).2
        exact ⟨⟨v,cv⟩,mem_filter.mpr ⟨mem_univ _,pv⟩,rfl⟩
    rw [←card,←card_union_of_disjoint]
    · congr 1
      ext v
      by_cases eq : c v = j
      · have no : ¬ t v := fun h => outside v h eq
        simp [inside,S,eq,no]
      · simp [inside,S,eq,off v eq]
    · apply disjoint_left.mpr
      intro v vi vt
      exact outside v (mem_filter.mp vt).2 ((mem_filter.mp (mem_filter.mp vi).1).2)
  constructor
  · apply split (r x.1) (fun v => j < c v)
    · intro v ne
      rcases lt_or_gt_of_ne ne with h|h
      · have neg := (ord v x.1 (by simpa only [x.2] using h)).2
        exact iff_of_false neg (not_lt_of_gt h)
      · exact iff_of_true (ord x.1 v (by simpa only [x.2] using h)).1 h
    · intro v h; exact ne_of_gt h
  · apply split (fun v => r v x.1) (fun v => c v < j)
    · intro v ne
      rcases lt_or_gt_of_ne ne with h|h
      · exact iff_of_true (ord v x.1 (by simpa only [x.2] using h)).1 h
      · exact iff_of_false (ord x.1 v (by simpa only [x.2] using h)).2 (not_lt_of_gt h)
    · intro v h; exact ne_of_lt h

omit [Fintype V] in
private theorem index_eq {p : I → I → Prop} {r : V → V → Prop} {c : V → J}
    (ord : Ordered r c) (conn : Connected (incomparable p)) (e : p ↪r r) (x y : I) :
    c (e x) = c (e y) := by
  induction conn.2 x y with
  | rel a b h =>
    rcases lt_trichotomy (c (e a)) (c (e b)) with lt|eq|gt
    · exact (h.1 (e.map_rel_iff.mp (ord _ _ lt).1)).elim
    · exact eq
    · exact (h.2 (e.map_rel_iff.mp (ord _ _ gt).1)).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Distribute all embeddings of an indecomposable order over the labeled blocks. -/
def embeddings {p : I → I → Prop} {r : V → V → Prop} {c : V → J}
    (ord : Ordered r c) (conn : Connected (incomparable p)) (u : I) :
    (p ↪r r) ≃ (Σ j : J, p ↪r localRel r c j) where
  toFun e := ⟨c (e u),⟨⟨fun x => ⟨e x,index_eq ord conn e x u⟩,fun _ _ h =>
    e.injective (congrArg Subtype.val h)⟩,e.map_rel_iff⟩⟩
  invFun e := ⟨⟨fun x => (e.2 x).1,fun _ _ h => e.2.injective (Subtype.ext h)⟩,e.2.map_rel_iff⟩
  left_inv e := rfl
  right_inv := by
    rintro ⟨j,e⟩
    have unique {j l : J} (f : p ↪r localRel r c j) (g : p ↪r localRel r c l)
        (agree : ∀ x,(f x).1=(g x).1) :
        (⟨j,f⟩ : Σ i : J,p ↪r localRel r c i)=⟨l,g⟩ := by
      have eq := (f u).2.symm.trans ((congrArg c (agree u)).trans (g u).2)
      subst l
      exact congrArg (Sigma.mk j) (RelEmbedding.ext fun x => Subtype.ext (agree x))
    exact unique _ _ (fun _ => rfl)

omit [Fintype V] in
theorem assemble {r : V → V → Prop} {s : W → W → Prop} {c : V → J} {d : W → J}
    (a : Ordered r c) (b : Ordered s d) (pieces : ∀ j,localRel r c j ≃r localRel s d j) :
    Nonempty (r ≃r s) := by
  let e := Equiv.ofFiberEquiv fun j => (pieces j).toEquiv
  have pos (x) : d (e x)=c x := Equiv.ofFiberEquiv_map _ x
  have atCell {j} (x : Cell c j) : e x.1 = (pieces j x).1 := by
    rcases x with ⟨x,rfl⟩
    rfl
  refine ⟨⟨e,fun {x y} => ?_⟩⟩
  rcases lt_trichotomy (c x) (c y) with lt|eq|gt
  · exact iff_of_true (b _ _ (by rwa [pos,pos])).1 (a _ _ lt).1
  · let u : Cell c (c x) := ⟨x,rfl⟩
    let v : Cell c (c x) := ⟨y,eq.symm⟩
    change s (e u.1) (e v.1) ↔ r u.1 v.1
    rw [atCell u,atCell v]
    exact (pieces _).map_rel_iff
  · exact iff_of_false (b _ _ (by rwa [pos,pos])).2 (a _ _ gt).2

end
end ThreeProblems.Core.OrdinalBlocks
