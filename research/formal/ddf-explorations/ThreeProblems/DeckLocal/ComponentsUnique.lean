import DeckLocal.ComponentsGrow
import DeckLocal.ComponentsGluing

/-! Recognizing a component occupying exactly one card and more than half the host. -/

namespace DeckLocal.Components

open scoped Classical

variable {I A B : Type}

private def factorEmbedding {p : I → I → Prop} {r : A → A → Prop}
    (f : p ↪r r) (S : Set A) (h : Set.range f ⊆ S) : p ↪r restrict r S where
  toFun x := ⟨f x,h ⟨x,rfl⟩⟩
  inj' := fun _ _ e => f.injective (congrArg Subtype.val e)
  map_rel_iff' := f.map_rel_iff

/-- If every source occurrence has the same vertex set, equality of the
labeled counts makes any chosen target occurrence unique as a vertex set. -/
theorem transfer_unique [Finite I] [Finite A] [Finite B]
    {p : I → I → Prop} {r : A → A → Prop} {s : B → B → Prop}
    (ref : p ↪r r) (occ : p ↪r s) (unique : ∀ f : p ↪r r, Set.range f ⊆ Set.range ref)
    (total : Nat.card (p ↪r r) = Nat.card (p ↪r s)) :
    ∀ g : p ↪r s, Set.range g ⊆ Set.range occ := by
  let move (f : p ↪r r) : p ↪r s :=
    ((factorEmbedding f _ (unique f)).trans (imageIso ref).symm.toRelEmbedding).trans occ
  have inj : Function.Injective move := by
    intro f g e
    ext x
    have he := DFunLike.congr_fun e x
    have h₁ := occ.injective he
    have h₂ := (imageIso ref).symm.injective h₁
    exact congrArg Subtype.val h₂
  have sur := ((Nat.bijective_iff_injective_and_card move).mpr ⟨inj,total⟩).2
  intro g
  obtain ⟨f,rfl⟩ := sur g
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

private theorem only_full_range [Finite I] [Finite A] {p : I → I → Prop} {r : A → A → Prop}
    {S : Set A} (cut : matchesCut False False r S) (conn : Connected p)
    (size : Nat.card I=S.ncard) (half : Sᶜ.ncard < S.ncard) (f : p ↪r r) : Set.range f=S := by
  have rangeSize : (Set.range f).ncard=Nat.card I := (Nat.card_congr (imageIso f).toEquiv).symm
  rcases image_one_side cut conn f with inside|outside
  · exact Set.eq_of_subset_of_ncard_le inside (by omega)
  · have le := Set.ncard_le_ncard outside
    omega

/-- At the card-size boundary one extra point cannot be observed directly.
Regrowing a connected card through that point creates a second occurrence,
which the source count rules out. -/
theorem majority_match [Finite A] [Finite B] {r : A → A → Prop} {s : B → B → Prop}
    {k : ℕ} {S : Set A} (counts : CountsThrough k r s) (conn : Connected (restrict r S))
    (cut : matchesCut False False r S) (size : S.ncard=k) (half : Sᶜ.ncard<S.ncard) :
    ∃ T : Set B, matchesCut False False s T ∧ Nonempty (restrict r S ≃r restrict s T) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have cap : Fintype.card S ≤ k := by rw [Set.fintypeCard_eq_ncard,size]
  obtain ⟨f⟩ := (compare_occurrences counts (restrict r S) cap).mp ⟨inclusion r S⟩
  let T := Set.range f
  let e : restrict r S ≃r restrict s T := imageIso f
  have tsize : T.ncard=S.ncard := (Nat.card_congr e.toEquiv).symm
  have conT := connected_iso e conn
  have one (g : restrict r S ↪r r) : Set.range g ⊆ Set.range (inclusion r S) := by
    rw [only_full_range cut conn rfl half g]
    exact fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have only := transfer_unique (inclusion r S) f one (counts S (restrict r S) cap)
  refine ⟨T,?_,⟨e⟩⟩
  intro x hx y hy
  have no : ¬(s x y ∨ s y x) := by
    intro adj
    have cn := insert_connected conT hx adj
    have vp : 0<S.ncard := Nat.card_pos_iff.mpr ⟨conn.1,inferInstance⟩
    have cV : (insert y T).ncard=S.ncard+1 := (Set.ncard_insert_of_notMem hy).trans (congrArg (·+1) tsize)
    obtain ⟨U,_,hit,hcard,cu⟩ := connected_subset_through cn (Set.mem_insert y T) (k-1) (by omega)
    have uc : U.ncard=S.ncard := by omega
    have capU : Fintype.card U ≤ k := by rw [Set.fintypeCard_eq_ncard,uc,size]
    obtain ⟨g⟩ := (compare_occurrences counts (restrict s U) capU).mpr ⟨inclusion s U⟩
    have same := only_full_range cut cu uc half g
    have j := imageIso g
    rw [same] at j
    let other := j.symm.toRelEmbedding.trans (inclusion s U)
    have hyU : y∈Set.range other := by
      refine ⟨j ⟨y,hit⟩,?_⟩
      change (j.symm (j ⟨y,hit⟩)).val = y
      rw [j.symm_apply_apply]
    exact hy (only other hyU)
  exact ⟨iff_false_intro fun e => no (.inl e),iff_false_intro fun e => no (.inr e)⟩

end DeckLocal.Components
