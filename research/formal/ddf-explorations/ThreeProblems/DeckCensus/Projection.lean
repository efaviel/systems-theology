import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# Soundness of the all-card projection test

This module proves the inference used by the direct census audit. The
representative coverage and numerical separation checks are external finite
computations. The theorems below do not assert their results as axioms.
-/

namespace DeckCensus

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev CardMatrix := List (List Bool)

/-- A directed matrix weight independent of the listing of its vertices. -/
structure CardWeight (n : ℕ) (A : Type*) where
  weight : CardMatrix → A
  perm : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (a b : List (Fin n)),
    a.Perm b → weight (cardMatrix q a) = weight (cardMatrix q b)

variable {n k : ℕ} {A : Type*}
variable {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- The multiset quotient forgets the order chosen inside one card. -/
def CardWeight.value (w : CardWeight n A)
    (q : Fin n → Fin n → Prop) [DecidableRel q] (l : Multiset (Fin n)) : A :=
  Quot.liftOn l (fun a => w.weight (cardMatrix q a)) (fun a b h => w.perm q a b h)

theorem CardWeight.value_iso (w : CardWeight n A) (e : r ≃r s) (l : Multiset (Fin n)) :
    w.value s (l.map e) = w.value r l := by
  induction l using Quot.inductionOn with
  | _ a =>
    change w.weight (cardMatrix s (a.map e)) = w.weight (cardMatrix r a)
    simp [cardMatrix, List.map_map, Function.comp_def, e.map_rel_iff]

variable [AddCommMonoid A]

/-- A weighted sum works in every additive commutative monoid, including
the ring of integers modulo 2^64 used by the unsigned implementation. -/
def projection (w : CardWeight n A) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (j : ℕ) : A :=
  (((Finset.univ : Finset (Fin n)).val.powersetCard j).map (w.value q)).sum

theorem projection_eq_list (w : CardWeight n A) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (j : ℕ) :
    projection w q j =
      ((eventCards n j).map fun l => w.weight (cardMatrix q l)).sum := by
  simp only [projection, Finset.val_univ_fin, Multiset.powersetCard_coe, Multiset.map_coe,
    List.map_map, Function.comp_def, eventCards]
  rfl

theorem projection_eq_of_sameDeck (w : CardWeight n A) (h : SameDeck r s k) :
    projection w r k = projection w s k := by
  obtain ⟨f, g, hf, hg, hm⟩ := h
  have he := (hm.map w.weight).sum_eq
  have f' (l) := w.perm r (f l) l (hf l)
  have g' (l) := w.perm s (g l) l (hg l)
  simp only [List.map_map, Function.comp_def, f', g'] at he
  rw [projection_eq_list, projection_eq_list]
  exact he

theorem projection_eq_of_iso (w : CardWeight n A) (e : r ≃r s) :
    projection w r k = projection w s k := by
  let u := (Finset.univ : Finset (Fin n)).val
  have he : u.map e = u := by
    have hu : (Finset.univ : Finset (Fin n)).map e.toEquiv.toEmbedding = Finset.univ := by
      ext i
      exact iff_of_true
        (Finset.mem_map.mpr ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩)
        (Finset.mem_univ i)
    exact congrArg Finset.val hu
  change ((u.powersetCard k).map (w.value r)).sum = ((u.powersetCard k).map (w.value s)).sum
  conv_rhs => rw [← he, Multiset.powersetCard_map, Multiset.map_map]
  simp only [Function.comp_def, w.value_iso e]

/-- Coverage only needs one labelling of each input. Within a tied bucket,
comparisons with a single representative suffice by transitivity. -/
theorem audit_sound {ι : Type*}
    (w : CardWeight n A) (T : ι → Fin n → Fin n → Prop)
    [∀ i, DecidableRel (T i)]
    (left : ∃ i, Nonempty (r ≃r T i)) (right : ∃ j, Nonempty (s ≃r T j))
    (check : ∀ i j, projection w (T i) k = projection w (T j) k →
      ∃ a, IsoOrDual (T i) (T a) ∧ IsoOrDual (T j) (T a))
    (h : SameDeck r s k) : IsoOrDual r s := by
  obtain ⟨i, ⟨ei⟩⟩ := left
  obtain ⟨j, ⟨ej⟩⟩ := right
  have he : projection w (T i) k = projection w (T j) k :=
    (projection_eq_of_iso w ei).symm.trans
      ((projection_eq_of_sameDeck w h).trans (projection_eq_of_iso w ej))
  obtain ⟨a, hi, hj⟩ := check i j he
  have li : IsoOrDual r (T i) := Or.inl ⟨ei⟩
  have rj : IsoOrDual s (T j) := Or.inl ⟨ej⟩
  exact (li.trans hi).trans (rj.trans hj).symm

end DeckCensus
