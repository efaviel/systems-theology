import DeckLocal.ComponentsOrdinal

/-! Reconstructing a largest ordinal end factor, including equally sized ends. -/

namespace DeckLocal.Components

open Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {A I : Type}

/-- Distinct incomparable points are joined. Including loops does not change connectivity. -/
def incomparable (r : A → A → Prop) (x y : A) : Prop := ¬r x y ∧ ¬r y x

private theorem on_one_side {r : I → I → Prop} {s : A → A → Prop} {T : Set A}
    (cut : matchesCut True False s T) (f : r ↪r s) (conn : Connected (incomparable r)) :
    (∀ i, f i∈T) ∨ (∀ i,f i∉T) := by
  have stable {i j} (path : EqvGen (incomparable r) i j) : f i∈T ↔ f j∈T := by
    induction path with
    | rel i j inc =>
      constructor
      · intro hi
        by_contra hj
        exact inc.1 (f.map_rel_iff.mp ((cut (f i) hi (f j) hj).1.mpr trivial))
      · intro hj
        by_contra hi
        exact inc.2 (f.map_rel_iff.mp ((cut (f j) hj (f i) hi).1.mpr trivial))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨base⟩ := conn.1
  by_cases h : f base∈T
  · exact Or.inl fun i => (stable (conn.2 base i)).mp h
  · exact Or.inr fun i hi => h ((stable (conn.2 i base)).mp hi)

private def restrictTarget {r : I → I → Prop} {s : A → A → Prop} (T : Set A) (f : r ↪r s)
    (inside : ∀ i,f i∈T) : r ↪r restrict s T where
  toFun i := ⟨f i,inside i⟩
  inj' := fun _ _ h => f.injective (congrArg Subtype.val h)
  map_rel_iff' := f.map_rel_iff

private theorem locate_large [Fintype A] {r s : A → A → Prop} {S : Set A} {k : ℕ}
    (source : matchesCut True False r S) (target : matchesCut True False s S)
    (conn : Connected (incomparable (restrict r S))) (counts : CountsThrough k r s)
    (large : Sᶜ.ncard ≤ S.ncard) (budget : S.ncard ≤ k)
    (room : Nat.card A < 2*k) : Nonempty (restrict r S ≃r restrict s S) := by
  classical
  have finish (f : restrict r S ↪r s) (h : ∀ i,f i∈S) : Nonempty (restrict r S ≃r restrict s S) := by
    let g := restrictTarget S f h
    exact ⟨RelIso.ofSurjective g (Finite.injective_iff_bijective.mp g.injective).2⟩
  by_cases smaller : Sᶜ.ncard < S.ncard
  · have cap : Fintype.card S ≤ k := by rwa [Set.fintypeCard_eq_ncard]
    obtain ⟨f⟩ := (compare_occurrences counts _ cap).mp ⟨inclusion r S⟩
    rcases on_one_side target f conn with h|h
    · exact finish f h
    · let g := restrictTarget Sᶜ f h
      have le := Fintype.card_le_of_injective g g.injective
      simp only [Set.fintypeCard_eq_ncard] at le
      omega
  · have same : S.ncard=Sᶜ.ncard := by omega
    have size := S.ncard_add_ncard_compl
    have extra : S.ncard+1 ≤ k := by omega
    have positive := Nat.card_pos_iff.mpr ⟨conn.1,inferInstance⟩
    have pos : 0 < Sᶜ.ncard := same ▸ positive
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp pos).1
    let y := w.val
    let U := insert y S
    have uy : y∈U := Set.mem_insert _ _
    have cap : Fintype.card U ≤ k := by
      rw [Set.fintypeCard_eq_ncard,Set.ncard_insert_of_notMem w.property]
      exact extra
    obtain ⟨q⟩ := (compare_occurrences counts _ cap).mp ⟨inclusion r U⟩
    let lift : restrict r S ↪r restrict r U :=
      ⟨⟨fun i => ⟨i.val,Set.mem_insert_of_mem y i.property⟩,fun _ _ h =>
        Subtype.ext (congrArg (fun v : U => v.val) h)⟩,Iff.rfl⟩
    let f := lift.trans q
    rcases on_one_side target f conn with h|h
    · exact finish f h
    · let g := restrictTarget Sᶜ f h
      have sur := ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨g.injective,by simpa only [Set.fintypeCard_eq_ncard] using same⟩).2
      let v : U := ⟨y,uy⟩
      obtain ⟨x⟩ := conn.1
      have edge : s (f x) (q v) := q.map_rel_iff.mpr ((source x.val x.property y w.property).1.mpr trivial)
      have out : q v∉S := fun hv => (target (q v) hv (f x) (h x)).2.mp edge
      obtain ⟨i,hi⟩ := sur ⟨q v,out⟩
      have equal : lift i=v := q.injective (congrArg Subtype.val hi)
      exact (w.property ((congrArg Subtype.val equal) ▸ i.property)).elim

/-- A largest end factor with connected incomparability graph is located
inside any competitor. If the two sides have equal size, one extra point
above the lower factor selects its position. -/
theorem reconstruct_ordinal_end_counts {B : Type} [Fintype A] [Fintype B] {k : ℕ}
    {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s] (decks : CountsThrough k r s)
    (degrees : degreeProfile r=degreeProfile s) {S : Set A} (cut : matchesCut True False r S)
    (conn : Connected (incomparable (restrict r S))) (large : Sᶜ.ncard ≤ S.ncard)
    (budget : S.ncard ≤ k) (room : Nat.card A < 2*k) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degrees
  let t x y := s (e x) (e y)
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have matched := ordinal_cut_forced cut (fun x => (outDeg_congr iso x).trans (labels x).1)
    (fun x => (inDeg_congr iso x).trans (labels x).2)
  have counts := counts_congr (RelIso.refl _) iso.symm decks
  obtain ⟨left⟩ := locate_large cut matched conn counts large budget room
  obtain ⟨f⟩ := reconstruct_with_common cut matched left counts rfl (large.trans budget)
  exact ⟨f.trans iso⟩

theorem reconstruct_ordinal_end_lower {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (cap : k ≤ n)
    (degrees : degreeProfile r=degreeProfile s) {S : Set (Fin n)} (cut : matchesCut True False r S)
    (conn : Connected (incomparable (restrict r S))) (large : Sᶜ.ncard ≤ S.ncard)
    (budget : S.ncard ≤ k) (room : n < 2*k) : Nonempty (r ≃r s) :=
  reconstruct_ordinal_end_counts (counts_of_raw_deck deck cap) degrees cut conn large budget (by simpa using room)

theorem reconstruct_ordinal_end_upper {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (cap : k ≤ n)
    (degrees : degreeProfile r=degreeProfile s) {S : Set (Fin n)} (cut : matchesCut False True r S)
    (conn : Connected (incomparable (restrict r S))) (large : Sᶜ.ncard ≤ S.ncard)
    (budget : S.ncard ≤ k) (room : n < 2*k) : Nonempty (r ≃r s) := by
  have cp : matchesCut True False (flipRel r) S := fun x hx y hy =>
    ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
  have eq : incomparable (restrict (flipRel r) S)=incomparable (restrict r S) :=
    funext fun _ => funext fun _ => propext and_comm
  have prof := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degrees).trans (degreeProfile_flip s).symm)
  obtain ⟨e⟩ := reconstruct_ordinal_end_lower (sameDeck_flip deck cap) cap prof cp (eq ▸ conn) large budget room
  exact ⟨relIsoFlip e⟩

/-- Both ordinal factors may be arbitrary internally. Connectedness for
incomparability expresses that each is one ordinally indecomposable block. -/
theorem reconstruct_two_ordinal_counts {B : Type} [Fintype A] [Fintype B] {k : ℕ}
    {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (decks : CountsThrough k r s) (degrees : degreeProfile r=degreeProfile s) {S : Set A}
    (cut : matchesCut True False r S) (left : Connected (incomparable (restrict r S)))
    (right : Connected (incomparable (restrict r Sᶜ))) (a : S.ncard ≤ k) (b : Sᶜ.ncard ≤ k)
    (room : Nat.card A < 2*k) : Nonempty (r ≃r s) := by
  by_cases large : Sᶜ.ncard ≤ S.ncard
  · exact reconstruct_ordinal_end_counts decks degrees cut left large a room
  · have cp : matchesCut True False (flipRel r) Sᶜ := fun x hx y hy => cut y (by simpa using hy) x hx
    have eq : incomparable (restrict (flipRel r) Sᶜ)=incomparable (restrict r Sᶜ) :=
      funext fun _ => funext fun _ => propext and_comm
    have prof := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degrees).trans (degreeProfile_flip s).symm)
    obtain ⟨e⟩ := reconstruct_ordinal_end_counts (counts_flip decks) prof cp (eq ▸ right)
      (by simpa only [compl_compl] using (Nat.le_of_not_ge large)) b room
    exact ⟨relIsoFlip e⟩

#print axioms reconstruct_ordinal_end_lower
#print axioms reconstruct_ordinal_end_upper
#print axioms reconstruct_two_ordinal_counts

end DeckLocal.Components
