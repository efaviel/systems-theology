import DeckLocal.ParityLowerCuts
import DeckPaths.FoldAsymptotic

/-! # Directed deck agreement from all arm levels of the signed-face orders -/

namespace DeckLocal.ParityLower
open DeckParity Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

variable {t L n j : ℕ} {ε : Bit}

private noncomputable def pick (g : ℕ) (V : Finset (Fin t)) : Option (Cut t L) := by
  classical
  exact if h : ∃ c : Cut t L, c.pos=g ∧ c.left ∈ V ∧ c.right ∈ V then some h.choose else none

private noncomputable def plan (E : Tail t L ↪ Fin n) (S : Finset (Fin n)) : Option (Cut t L) :=
  if hg : (gaps E S).Nonempty then
    let g := (gaps E S).min' hg
    pick g (vacant E S g)
  else none

private theorem plan_spec (E : Tail t L ↪ Fin n) (S : Finset (Fin n))
    (hg : (gaps E S).Nonempty) :
    ∃ c : Cut t L, plan E S = some c ∧ c.pos = (gaps E S).min' hg ∧
      c.left ∈ vacant E S c.pos ∧ c.right ∈ vacant E S c.pos := by
  classical
  let g := (gaps E S).min' hg
  have hgap : 1 < (vacant E S g).card := (mem_filter.mp ((gaps E S).min'_mem hg)).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hgap
  have witness : ∃ c : Cut t L, c.pos=g ∧ c.left ∈ vacant E S g ∧ c.right ∈ vacant E S g :=
    ⟨⟨g,a,b,hab,((mem_vacant E).mp ha).1,((mem_vacant E).mp hb).1⟩,rfl,ha,hb⟩
  obtain ⟨eq,hl,hr⟩ := witness.choose_spec
  refine ⟨witness.choose, ?_,eq,eq.symm ▸ hl,eq.symm ▸ hr⟩
  simp only [plan, dite_eq_left hg, pick, dite_eq_left witness, g]

private def tailEvent (e : Carrier t L ε ≃ Fin n) : Tail t L ↪ Fin n where
  toFun p := e (.inr (.inr p))
  inj' _ _ h := Sum.inr.inj (Sum.inr.inj (e.injective h))

private noncomputable def permutation (e : Carrier t L ε ≃ Fin n) {a b : Fin t}
    (h : a ≠ b) (c : Cut t L) : Equiv.Perm (Fin n) :=
  (e.symm.trans (c.across ε)).trans ((align ε h L).symm.trans e)

private theorem permutation_tail (e : Carrier t L ε ≃ Fin n) {a b : Fin t}
    (h : a ≠ b) (c : Cut t L) (p : Tail t L) :
    permutation e h c (tailEvent e p) = tailEvent e (c.onTail p) := by
  change e ((align ε h L).symm (c.across ε (e.symm (e (.inr (.inr p)))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem safe_of_mem (e : Carrier t L ε ≃ Fin n) (S : Finset (Fin n)) (c : Cut t L)
    (hl : c.left ∈ vacant (tailEvent e) S c.pos)
    (hr : c.right ∈ vacant (tailEvent e) S c.pos) {x : Fin n} (hx : x ∈ S) :
    c.Safe (e.symm x) := by
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  rcases w with w | w | ⟨⟨g,i⟩,hp⟩
  · trivial
  · trivial
  change g = c.pos → i ≠ c.left ∧ i ≠ c.right
  rintro rfl
  constructor
  · rintro rfl
    exact ((mem_vacant _).mp hl).2 hp hx
  · rintro rfl
    exact ((mem_vacant _).mp hr).2 hp hx

private theorem partial_rel (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (h : a ≠ b)
    (S : Finset (Fin n)) (c : Cut t L) (hl : c.left ∈ vacant (tailEvent e) S c.pos)
    (hr : c.right ∈ vacant (tailEvent e) S c.pos)
    (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S) :
    (bounded ((align ε h L).symm.trans e)).before (permutation e h c x) (permutation e h c y) ↔
    (bounded e).before x y := by
  change Before (((align ε h L).symm.trans e).symm (((align ε h L).symm.trans e) _))
    (((align ε h L).symm.trans e).symm (((align ε h L).symm.trans e) _)) ↔ _
  simp only [Equiv.symm_apply_apply]
  exact c.before _ _ (safe_of_mem e S c hl hr hx) (safe_of_mem e S c hl hr hy)

/-- A cut is always available below the full tapered threshold, for any numbering. -/
theorem tapered_deck (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (h : a ≠ b)
    (hj : j < cutoff t L) :
    SameDeck (bounded e).before (bounded ((align ε h L).symm.trans e)).before j := by
  classical
  let E := tailEvent e
  let φ (S : Finset (Fin n)) := (plan E S).elim (Equiv.refl _) (permutation e h)
  apply DeckAlgebra.sameDeck_of_stable_perms _ _ φ
  · intro S hS
    have hg := has_gap E (by have := a.isLt; omega) S (hS ▸ hj)
    obtain ⟨c,hc,cutPos,_,_⟩ := plan_spec E S hg
    have hφ : φ S = permutation e h c := by simp [φ,hc]
    have eqG := c.gaps_image (permutation e h c) (permutation_tail e h c) S
    have eqV := c.cut_row_image (permutation e h c) (permutation_tail e h c) S
    have same : plan E (S.image (permutation e h c)) = plan E S := by
      unfold plan
      change gaps E (S.image (permutation e h c)) = gaps E S at eqG
      simp only [eqG, dite_eq_left hg]
      rw [← cutPos]
      exact congrArg (pick c.pos) eqV
    change (plan E (S.image (φ S))).elim _ _ = (plan E S).elim _ _
    rw [hφ,same]
  · intro S hS
    have hg := has_gap E (by have := a.isLt; omega) S (hS ▸ hj)
    obtain ⟨c,hc,_,hl,hr⟩ := plan_spec E S hg
    have hφ : φ S = permutation e h c := by simp [φ,hc]
    rw [hφ]
    exact partial_rel e h S c hl hr

theorem exact_tapered_decks (ht : 2 ≤ t) (hj : j < cutoff t L) :
    SameDeck (positiveOrder ht L).before (negativeOrder ht L).before j :=
  tapered_deck (enumerate 0 ht L) (first_ne_second ht) hj

theorem tapered_connected_collision {k : ℕ} (ht : 4 ≤ t) (hL : 2 ≤ L) (hk : k < cutoff t L) :
    orderSize t L ∈ ConnectedCollisionSizes k := by
  exact ⟨positiveOrder (by omega) L,negativeOrder (by omega) L,inferInstance,inferInstance,
    DeckPaths.Fold.exact_five ht hL,
    fun i => exact_tapered_decks _ ((Nat.le_of_lt_succ i.isLt).trans_lt hk),
    DeckSeparation.exact_separation ht hL,
    (DeckPaths.Fold.exact_connected (by omega) hL).1,
    (DeckPaths.Fold.exact_connected (by omega) hL).2⟩

#print axioms tapered_deck
#print axioms tapered_connected_collision

end DeckLocal.ParityLower
