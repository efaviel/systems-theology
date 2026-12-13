import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.EdgeMomentDef
import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Directed tuple weights and the third edge degree moment

A tuple determines the set of vertices that occur in it. Its weight can
therefore be summed over surjections onto each induced card. This counts
tuples with repeated vertices, including tuples whose endpoints coincide,
for arbitrary finite directed relations.
-/

namespace DeckGraphs

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n k j : ℕ}

private def support (x : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image x

private def tupleValue (W : (Fin k → Fin k → Bool) → ℕ)
    (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin k → Fin n) :=
  W (fun a b => decide (r (x a) (x b)))

private def onSupport (W : (Fin k → Fin k → Bool) → ℕ)
    (r : Fin n → Fin n → Prop) [DecidableRel r] (S : Finset (Fin n)) :=
  ∑ x ∈ Finset.univ.filter (fun x => support x = S), tupleValue W r x

private noncomputable def matrixWeight (W : (Fin k → Fin k → Bool) → ℕ) (j : ℕ)
    (M : List (List Bool)) : ℕ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (Function.Surjective : (Fin k → Fin j) → Prop),
    W (fun a b => (M.getD (x a).val []).getD (x b).val false)

private theorem getD_map_fin {α β : Type*} (l : List α) (f : α → β) (d : β)
    (i : Fin l.length) : (l.map f).getD i.val d = f (l.get i) := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

private theorem matrixWeight_eq (W : (Fin k → Fin k → Bool) → ℕ)
    (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n))
    (hl : l.Nodup) (hj : l.length = j) :
    matrixWeight W j (cardMatrix r l) = onSupport W r l.toFinset := by
  classical
  subst j
  unfold matrixWeight onSupport
  apply Finset.sum_bij (fun x _ => l.get ∘ x)
  · intro x hx
    have surj := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    ext y
    simp only [support, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      Function.comp_apply, List.mem_iff_get]
    exact ⟨fun ⟨a, ha⟩ => ⟨x a, ha⟩, fun ⟨i, hi⟩ => by
      obtain ⟨a, rfl⟩ := surj i
      exact ⟨a, hi⟩⟩
  · intro x _ y _ h
    exact funext fun a => hl.injective_get (congrFun h a)
  · intro y hy
    have hs := (Finset.mem_filter.mp hy).2
    have he (v : Fin n) : (∃ a, y a = v) ↔ ∃ i, l.get i = v := by
      simpa only [support, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_get] using Finset.ext_iff.mp hs v
    choose x hx using fun a => (he (y a)).mp ⟨a, rfl⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hx⟩
    intro i
    obtain ⟨a, ha⟩ := (he (l.get i)).mpr ⟨i, rfl⟩
    exact ⟨a, hl.injective_get ((hx a).trans ha)⟩
  · intro x _
    unfold tupleValue
    congr 1
    funext a b
    simp only [cardMatrix, getD_map_fin, Function.comp_apply]

private theorem sum_event_subsets (j : ℕ) (F : Finset (Fin n) → ℕ) :
    ((eventCards n j).map (fun l => F l.toFinset)).sum =
      ∑ S ∈ Finset.univ.powersetCard j, F S := by
  let u : Finset (Fin n) := Finset.univ
  change _ = (((u.powersetCard j).val).map F).sum
  have hu := Finset.map_val_val_powersetCard u j
  calc
    _ = ((u.val.powersetCard j).map (fun S => F S.toFinset)).sum := by
      simp only [u, Finset.val_univ_fin, Multiset.powersetCard_coe, Multiset.map_coe,
        Multiset.sum_coe, eventCards, List.map_map, Function.comp_def]
      rfl
    _ = _ := by rw [← hu, Multiset.map_map]; simp

private theorem sameDeck_support (W : (Fin k → Fin k → Bool) → ℕ)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s j) :
    ∑ S ∈ Finset.univ.powersetCard j, onSupport W r S =
      ∑ S ∈ Finset.univ.powersetCard j, onSupport W s S := by
  obtain ⟨f, g, hf, hg, hcards⟩ := h
  have align (r : Fin n → Fin n → Prop) [DecidableRel r]
      (f : List (Fin n) → List (Fin n)) (hf : ∀ l, (f l).Perm l) :
      ((eventCards n j).map (fun l => matrixWeight W j (cardMatrix r (f l)))).sum =
        ∑ S ∈ Finset.univ.powersetCard j, onSupport W r S := by
    rw [← sum_event_subsets]
    congr 1
    apply List.map_congr_left
    intro l hl
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hl
    have hnod := ((List.pairwise_lt_finRange n).sublist hsub).nodup
    have hset : (f l).toFinset = l.toFinset := by
      ext v
      simp only [List.mem_toFinset]
      exact (hf l).mem_iff
    rw [matrixWeight_eq W r _ ((hf l).nodup_iff.mpr hnod) ((hf l).length_eq.trans hlen), hset]
  have he := (hcards.map (matrixWeight W j)).sum_eq
  simp only [List.map_map, Function.comp_def] at he
  exact (align r f hf).symm.trans (he.trans (align s g hg))

/-- Decks through size k determine every weighted sum of directed adjacency
matrices evaluated on ordered k-tuples, allowing repeated vertices. -/
theorem tupleWeight_of_sameDeck (W : (Fin k → Fin k → Bool) → ℕ)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : ∀ j ≤ k, SameDeck r s j) :
    ∑ x : Fin k → Fin n, W (fun a b => decide (r (x a) (x b))) =
      ∑ x : Fin k → Fin n, W (fun a b => decide (s (x a) (x b))) := by
  have decompose (q : Fin n → Fin n → Prop) [DecidableRel q] :
      ∑ x, tupleValue W q x = ∑ j ∈ Finset.range (k + 1),
        ∑ S ∈ Finset.univ.powersetCard j, onSupport W q S := by
    have maps : ∀ x ∈ (Finset.univ : Finset (Fin k → Fin n)),
        (support x).card ∈ Finset.range (k + 1) := by
      intro x _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [support] using (Finset.card_image_le (s := Finset.univ) (f := x))))
    rw [← Finset.sum_fiberwise_of_maps_to maps (tupleValue W q)]
    apply Finset.sum_congr rfl
    intro j _
    unfold onSupport
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp
  change _ = ∑ x, tupleValue W s x
  rw [decompose s, ← Finset.sum_congr rfl (fun j hj =>
    sameDeck_support W (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))]
  exact decompose r

private def flag (b : Bool) : ℕ := if b then 1 else 0

private def incidence {α : Type*} (A : α → α → Bool) (i j a : α) : ℕ :=
  flag (A i a) + 19 * flag (A a i) + 233 * flag (A j a) + 1009 * flag (A a j)

private def edgePattern (A : Fin 5 → Fin 5 → Bool) : ℕ :=
  if A 0 1 then incidence A 0 1 2 * incidence A 0 1 3 * incidence A 0 1 4 else 0

private def fiveEquiv (α : Type*) : (Fin 5 → α) ≃ α × α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3, f 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl

private theorem incidence_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (i j : Fin n) :
    ∑ a, incidence (fun x y => decide (r x y)) i j a =
      outDeg r i + 19 * inDeg r i + 233 * outDeg r j + 1009 * inDeg r j := by
  simp only [incidence, flag, decide_eq_true_eq, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, outDeg, inDeg]

private theorem edgePattern_sum (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (∑ x : Fin 5 → Fin n, edgePattern (fun a b => decide (r (x a) (x b)))) =
      edgeMoment r := by
  let score := incidence (fun x y => decide (r x y))
  let term (z : Fin n × Fin n × Fin n × Fin n × Fin n) : ℕ :=
    if r z.1 z.2.1 then
      score z.1 z.2.1 z.2.2.1 * score z.1 z.2.1 z.2.2.2.1 * score z.1 z.2.1 z.2.2.2.2
    else 0
  calc
    _ = ∑ z, term z := Fintype.sum_equiv (fiveEquiv (Fin n)) _ term (fun x => by
      simp only [edgePattern, term, fiveEquiv, Equiv.coe_fn_mk, decide_eq_true_eq]
      rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type, term, edgeMoment]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : r i j
      · simp only [ite_eq_left e, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [show (∑ a, score i j a) = _ from incidence_sum r i j]
        ring
      · simp [e]

/-- The directed decks through size five determine the cubic degree moment
at the two ends of each directed edge. -/
theorem edgeMoment_of_sameDeck {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (h : ∀ j ≤ 5, SameDeck r s j) :
    edgeMoment r = edgeMoment s :=
  (edgePattern_sum r).symm.trans ((tupleWeight_of_sameDeck edgePattern h).trans (edgePattern_sum s))

/-- Relabeling all five entries of a tuple preserves its matrix. -/
theorem edgeMoment_of_iso {m : ℕ} {r : Fin n → Fin n → Prop} {s : Fin m → Fin m → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : edgeMoment r = edgeMoment s := by
  rw [← edgePattern_sum, ← edgePattern_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 5)) e.toEquiv)
  intro x
  congr 1
  funext a b
  exact decide_eq_decide.mpr e.map_rel_iff.symm

end DeckGraphs
