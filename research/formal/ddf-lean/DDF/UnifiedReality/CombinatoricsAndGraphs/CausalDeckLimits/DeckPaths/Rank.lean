import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Directed decks from a matching on either of two ranks

The list-to-subset bridge follows DeckAlgebra.GapSwap. The certificate here
only requires an injective card map. The inverse on the chosen rank recovers
the correct permutation on the unrestricted opposite rank.
-/

namespace DeckPaths

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n j : ℕ}

private theorem cardFacts {l : List (Fin n)} (hl : l ∈ eventCards n j) :
    l.Pairwise (· < ·) ∧ l.toFinset.card = j := by
  obtain ⟨hs, hj⟩ := List.mem_sublistsLen.mp hl
  have h := (List.pairwise_lt_finRange n).sublist hs
  exact ⟨h, (List.toFinset_card_of_nodup h.nodup).trans hj⟩

private theorem sortCard (S : Finset (Fin n)) (hS : S.card = j) :
    S.sort (· ≤ ·) ∈ eventCards n j := by
  apply List.mem_sublistsLen.mpr
  refine ⟨List.sublist_of_subperm_of_pairwise ?_ (S.pairwise_sort (· ≤ ·))
    ((List.pairwise_lt_finRange n).imp le_of_lt), by simpa using hS⟩
  exact (S.sort_nodup _).subperm (fun x _ => List.mem_finRange x)

/-- Transport a card by a permutation chosen from that card. Assume the induced map
is injective on the finite deck. Relabeling the source card by the
pullback of the target's sorted order then matches the full directed matrices. -/
theorem sameDeck_of_injective_perms
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (φ : Finset (Fin n) → Equiv.Perm (Fin n))
    (hinjS : ∀ S T : Finset (Fin n), S.card = j → T.card = j → S.image (φ S) = T.image (φ T) → S = T)
    (hrel : ∀ S, S.card = j → ∀ x ∈ S, ∀ y ∈ S, s (φ S x) (φ S y) ↔ r x y) :
    SameDeck r s j := by
  let F := fun l : List (Fin n) => (l.toFinset.image (φ l.toFinset)).sort (· ≤ ·)
  have hF (l : List (Fin n)) : (F l).toFinset = l.toFinset.image (φ l.toFinset) :=
    Finset.sort_toFinset _ _
  have hmem : ∀ l ∈ eventCards n j, F l ∈ eventCards n j := by
    intro l hl
    apply sortCard
    rw [Finset.card_image_of_injective _ (φ _).injective, (cardFacts hl).2]
  have hinj : Set.InjOn F {l | l ∈ eventCards n j} := by
    intro l hl m hm heq
    have hl' := cardFacts hl
    have hm' := cardFacts hm
    have him := congrArg List.toFinset heq
    rw [hF, hF] at him
    have he := hinjS _ _ hl'.2 hm'.2 him
    exact hl'.1.eq_of_mem_iff hm'.1 (by simp [← List.mem_toFinset, he])
  have hnd : (eventCards n j).Nodup :=
    List.nodup_sublistsLen j (List.nodup_finRange n)
  have hnd' := (List.nodup_map_iff_inj_on hnd).mpr hinj
  have hperm : ((eventCards n j).map F).Perm (eventCards n j) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnd' hnd
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact List.mem_toFinset.mpr (hmem l hl)
    · rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd',
        List.length_map]
  let f := fun l => if l ∈ eventCards n j then (F l).map (φ l.toFinset).symm else l
  refine ⟨f, id, ?_, fun _ => .refl _, ?_⟩
  · intro l
    dsimp only [f]
    split_ifs with hl
    · have hndF := (cardFacts (hmem l hl)).1.nodup
      refine (List.perm_ext_iff_of_nodup (hndF.map (φ _).symm.injective)
        (cardFacts hl).1.nodup).mpr ?_
      intro x
      simp only [List.mem_map, F, Finset.mem_sort, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · exact fun hx => ⟨_, ⟨x, List.mem_toFinset.mpr hx, rfl⟩, Equiv.symm_apply_apply _ _⟩
    · exact .refl _
  · have hmap := hperm.map (cardMatrix s)
    rw [List.map_map] at hmap
    apply List.Perm.trans _ hmap
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro l hl
    dsimp only [f, Function.comp_apply]
    rw [ite_eq_left hl]
    unfold cardMatrix
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply List.map_congr_left
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp hy)
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (decide_eq_decide.mpr (hrel _ (cardFacts hl).2 _ hu _ hv)).symm


def subsets (D : Finset (Fin n)) (t : ℕ) := D.powerset.filter fun S => S.card ≤ t

/-- A permutation extends an isomorphism where the chosen rank is restricted
to S. Its inverse on that rank is recorded as a map of subsets. -/
structure Strip (r s : Fin n → Fin n → Prop) (L D : Finset (Fin n)) (t : ℕ)
    (φ : Finset (Fin n) → Equiv.Perm (Fin n)) (ψ : Finset (Fin n) → Finset (Fin n)) : Prop where
  preserve : ∀ S ∈ subsets D t, ∀ x, (φ S x ∈ L ↔ x ∈ L) ∧ (φ S x ∈ D ↔ x ∈ D)
  inverse : ∀ S ∈ subsets D t, ψ (S.image (φ S)) = S
  relation : ∀ S ∈ subsets D t, ∀ x y, (x ∈ D → x ∈ S) → (y ∈ D → y ∈ S) →
    (s (φ S x) (φ S y) ↔ r x y)

private theorem image_restrict (T D : Finset (Fin n)) (e : Equiv.Perm (Fin n))
    (hp : ∀ x, e x ∈ D ↔ x ∈ D) :
    (T.image e) ∩ D = (T ∩ D).image e := by
  ext y
  constructor
  · intro hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,(hp x).mp h2⟩,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h1,(hp x).mpr h2⟩

private theorem restricted {T D : Finset (Fin n)} {t : ℕ} (h : (T ∩ D).card ≤ t) :
    T ∩ D ∈ subsets D t :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,h⟩

variable {r s : Fin n → Fin n → Prop} {L U D : Finset (Fin n)}
  {a b : ℕ} {φ φL φU : Finset (Fin n) → Equiv.Perm (Fin n)}
  {ψ ψL ψU : Finset (Fin n) → Finset (Fin n)}

private theorem Strip.inj (H : Strip r s L D a φ ψ) {T W : Finset (Fin n)}
    (ht : (T ∩ D).card ≤ a) (hw : (W ∩ D).card ≤ a)
    (he : T.image (φ (T ∩ D)) = W.image (φ (W ∩ D))) : T = W := by
  have h := congrArg (fun X => ψ (X ∩ D)) he

  rw [image_restrict T D _ (fun x => (H.preserve _ (restricted ht) x).2),
      image_restrict W D _ (fun x => (H.preserve _ (restricted hw) x).2),
      H.inverse _ (restricted ht), H.inverse _ (restricted hw)] at h
  rw [h] at he
  exact Finset.image_injective (φ _).injective he

/-- If at most a vertices of one rank or at most b of another can be selected,
the two restricted matchings together certify every directed j-card. -/
theorem rankDeck [DecidableRel r] [DecidableRel s] (hL : Strip r s L L a φL ψL)
    (hU : Strip r s L U b φU ψU) (sep : Disjoint L U) (hj : j ≤ a + b + 1) :
    SameDeck r s j := by
  let F (T : Finset (Fin n)) := if (T ∩ L).card ≤ a then φL (T ∩ L) else φU (T ∩ U)
  have upper (T : Finset (Fin n)) (hT : T.card = j) (h : ¬ (T ∩ L).card ≤ a) :
      (T ∩ U).card ≤ b := by
    have hd : Disjoint (T ∩ L) (T ∩ U) := sep.mono Finset.inter_subset_right Finset.inter_subset_right
    have total : (T ∩ L).card + (T ∩ U).card ≤ T.card := by
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    omega
  have size (T : Finset (Fin n)) (hT : T.card = j) : ((T.image (F T)) ∩ L).card = (T ∩ L).card := by
    have hp (x) : F T x ∈ L ↔ x ∈ L := by
      dsimp only [F]
      split_ifs with h
      · exact (hL.preserve _ (restricted h) x).1
      · exact (hU.preserve _ (restricted (upper T hT h)) x).1
    rw [image_restrict T L _ hp, Finset.card_image_of_injective _ (F T).injective]
  apply sameDeck_of_injective_perms r s F
  · intro T W hT hW he
    have eq : (T ∩ L).card = (W ∩ L).card := by rw [← size T hT, he, size W hW]
    by_cases ht : (T ∩ L).card ≤ a
    · have hw : (W ∩ L).card ≤ a := by rwa [← eq]
      apply hL.inj ht hw
      simpa only [F, ite_eq_left ht, ite_eq_left hw] using he
    · have hw : ¬ (W ∩ L).card ≤ a := by rwa [← eq]
      apply hU.inj (upper T hT ht) (upper W hW hw)
      simpa only [F, ite_eq_right ht, ite_eq_right hw] using he
  · intro T hT x hx y hy
    dsimp only [F]
    split_ifs with ht
    · exact hL.relation _ (restricted ht) x y (fun h => Finset.mem_inter.mpr ⟨hx,h⟩)
        (fun h => Finset.mem_inter.mpr ⟨hy,h⟩)
    · exact hU.relation _ (restricted (upper T hT ht)) x y (fun h => Finset.mem_inter.mpr ⟨hx,h⟩)
        (fun h => Finset.mem_inter.mpr ⟨hy,h⟩)

end DeckPaths

