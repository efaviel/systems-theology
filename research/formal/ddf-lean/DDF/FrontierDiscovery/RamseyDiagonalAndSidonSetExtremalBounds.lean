import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Two-color Ramsey thresholds and finite Sidon sets

A simple graph records the red edges of a complete graph. Its complement records
the blue edges. The upper bounds use neighborhoods and degree sums, while the
lower bounds give concrete cyclic colorings. The additive results count the
images of the sum and positive-difference maps on two different domains.
-/

namespace DDF.FrontierDiscovery.RamseyDiagonalAndSidonSetExtremalBounds

open Finset SimpleGraph

section Ramsey

/-- Every red-blue coloring on `n` vertices has a red `r`-clique or a blue `s`-clique. -/
def RamseyOn (n r s : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (∃ t, G.IsNClique r t) ∨ (∃ t, Gᶜ.IsNClique s t)

/-- Transport a clique together with its vertex set along an induced embedding. -/
private theorem map_clique {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    H.IsNClique n (s.map f.toEmbedding) := by
  constructor
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact f.map_adj_iff.mpr (hs.1 hx hy (fun h => hab (congrArg _ h)))
  · simpa using hs.2

/-- Pull a coloring back to the first `m` vertices, then lift the resulting clique. -/
theorem ramseyOn_mono {m n r s : ℕ} (hmn : m ≤ n) (h : RamseyOn m r s) :
    RamseyOn n r s := by
  intro G
  let e := (Fin.castLEOrderEmb hmn).toEmbedding
  let f := SimpleGraph.Embedding.comap e G
  rcases h (G.comap e) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨_, map_clique f ht⟩
  · exact Or.inr ⟨_, map_clique (SimpleGraph.Embedding.complEquiv f) ht⟩

/-- In a triangle-free graph, every neighborhood is a clique of the opposite
color. Forbidding an opposite clique thus gives a strict degree bound. -/
theorem degree_lt_of_avoiding {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (red : G.CliqueFree 3) (blue : Gᶜ.CliqueFree k)
    (v : V) : G.degree v < k := by
  classical
  by_contra! hk
  obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (s := G.neighborFinset v) hk
  apply blue s
  refine ⟨?_, hcard⟩
  apply (G.isClique_compl).mpr
  intro x hx y hy hxy
  exact (G.isIndepSet_neighborSet_of_triangleFree red v)
    ((G.mem_neighborFinset v x).mp (hsub hx)) ((G.mem_neighborFinset v y).mp (hsub hy)) hxy

/-- On six vertices, both colors cannot have degree at most two at a vertex. -/
theorem ramsey_six : RamseyOn 6 3 3 := by
  classical
  intro G
  by_contra! avoid
  obtain ⟨red, blue⟩ := avoid
  have hr := degree_lt_of_avoiding red blue (0 : Fin 6)
  have hb := degree_lt_of_avoiding (G := Gᶜ) (k := 3) blue
    (by rw [compl_compl]; exact red)
    (0 : Fin 6)
  rw [G.degree_compl, Fintype.card_fin] at hb
  omega

/-- Six blue neighbors force either a red triangle among them, or a blue
triangle which extends through their common blue neighbor. -/
private theorem blue_degree_lt_six {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (red : G.CliqueFree 3) (blue : Gᶜ.CliqueFree 4)
    (v : Fin n) : Gᶜ.degree v < 6 := by
  classical
  by_contra! h
  let s := Gᶜ.neighborFinset v
  let e : Fin 6 ↪ Fin n := (s.orderEmbOfCardLe h).toEmbedding
  let f := SimpleGraph.Embedding.comap e G
  rcases ramsey_six (G.comap e) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact red _ (map_clique f ht)
  · let g := SimpleGraph.Embedding.complEquiv f
    refine blue _ ((map_clique g ht).insert (a := v) ?_)
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset v _).mp (s.orderEmbOfCardLe_mem h i)

/-- The two neighborhood bounds leave a single possible red degree on nine vertices. -/
private theorem forced_degree_three (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (red : G.CliqueFree 3) (blue : Gᶜ.CliqueFree 4) (v : Fin 9) :
    G.degree v = 3 := by
  have hr := degree_lt_of_avoiding red blue v
  have hb := blue_degree_lt_six G red blue v
  rw [G.degree_compl, Fintype.card_fin] at hb
  omega

/-- The degree sum of a hypothetical avoiding coloring would be the odd number 27. -/
theorem ramsey_nine : RamseyOn 9 3 4 := by
  classical
  intro G
  by_contra! avoid
  obtain ⟨red, blue⟩ := avoid
  have handshaking := G.sum_degrees_eq_twice_card_edges
  simp only [forced_degree_three G red blue, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at handshaking
  omega

/-- A finite certificate checks only vertex subsets of the specified size. -/
private theorem free_of_check {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (h : ∀ t ∈ (univ : Finset V).powersetCard k, ¬G.IsClique (t : Set V)) :
    G.CliqueFree k := by
  intro t ht
  exact h t (mem_powersetCard.mpr ⟨subset_univ _, ht.2⟩) ht.1

/-- The pentagon has neither a red triangle nor a blue triangle. -/
theorem pentagon_avoids :
    (cycleGraph 5).CliqueFree 3 ∧ (cycleGraph 5)ᶜ.CliqueFree 3 := by
  constructor <;> apply free_of_check <;> decide

/-- The Wagner graph uses cyclic differences 1, 4, and 7 in `Fin 8`. -/
def wagnerGraph : SimpleGraph (Fin 8) where
  Adj i j := j - i = 1 ∨ j - i = 4 ∨ j - i = 7
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel wagnerGraph.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option maxRecDepth 8192 in
/-- Checking triples and four-element sets certifies the eight-vertex obstruction. -/
theorem wagner_avoids : wagnerGraph.CliqueFree 3 ∧ wagnerGraphᶜ.CliqueFree 4 := by
  constructor <;> apply free_of_check <;> decide

private theorem fails_at_witness {n r s : ℕ} {G : SimpleGraph (Fin n)}
    (red : G.CliqueFree r) (blue : Gᶜ.CliqueFree s) : ¬RamseyOn n r s := by
  intro h
  rcases h G with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact red t ht
  · exact blue t ht

/-- An all-orders characterization of the diagonal threshold. -/
theorem ramsey_three_three_iff (n : ℕ) : RamseyOn n 3 3 ↔ 6 ≤ n := by
  refine ⟨fun h => ?_, fun hn => ramseyOn_mono hn ramsey_six⟩
  by_contra! hn
  exact fails_at_witness pentagon_avoids.1 pentagon_avoids.2 (ramseyOn_mono (by omega) h)

/-- An all-orders characterization of the off-diagonal threshold. -/
theorem ramsey_three_four_iff (n : ℕ) : RamseyOn n 3 4 ↔ 9 ≤ n := by
  refine ⟨fun h => ?_, fun hn => ramseyOn_mono hn ramsey_nine⟩
  by_contra! hn
  exact fails_at_witness wagner_avoids.1 wagner_avoids.2 (ramseyOn_mono (by omega) h)

/-- The Ramsey number is the infimum of the orders forcing a clique in either color. -/
noncomputable def ramseyNumber (r s : ℕ) : ℕ := sInf {n | RamseyOn n r s}

theorem ramsey_three_three : ramseyNumber 3 3 = 6 := by
  unfold ramseyNumber
  apply le_antisymm (Nat.sInf_le ramsey_six)
  exact le_csInf ⟨6, ramsey_six⟩ (fun n hn => (ramsey_three_three_iff n).mp hn)

theorem ramsey_three_four : ramseyNumber 3 4 = 9 := by
  unfold ramseyNumber
  apply le_antisymm (Nat.sInf_le ramsey_nine)
  exact le_csInf ⟨9, ramsey_nine⟩ (fun n hn => (ramsey_three_four_iff n).mp hn)

end Ramsey

section Mantel

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Mantel's bound with the integer floor, including empty and singleton graphs. -/
theorem mantel (h : G.CliqueFree 3) : G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  simpa only [turanNumber_two] using (CliqueFree.card_edgeFinset_le (r := 2) h)

/-- The even and odd residue classes give the balanced complete bipartite extremizer. -/
theorem mantel_attained (n : ℕ) :
    (turanGraph n 2).CliqueFree 3 ∧ (turanGraph n 2).edgeFinset.card = n ^ 2 / 4 :=
  ⟨turanGraph_cliqueFree (by decide : 0 < 2), turanNumber_two⟩

/-- Among triangle-free graphs, equality characterizes the extremizer up to isomorphism. -/
theorem mantel_equality_iff (h : G.CliqueFree 3) :
    G.edgeFinset.card = Fintype.card V ^ 2 / 4 ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) 2) := by
  constructor
  · intro he
    apply (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 2)).mp
    exact ⟨h, fun H _ cf => he ▸ mantel H cf⟩
  · rintro ⟨f⟩
    exact f.card_edgeFinset_eq.trans (mantel_attained _).2

end Mantel

section Sidon

/-- Uniqueness of the sum of two elements in increasing or equal order.
The diagonal pairs are included. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- Strictly increasing pairs parametrize the positive differences. -/
def strictPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

/-- Weakly increasing pairs parametrize the unordered sums with repetition. -/
def sumPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2

private theorem mem_strictPairs {A : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ strictPairs A ↔ (a ∈ A ∧ b ∈ A) ∧ a < b := by
  simp [strictPairs]

private theorem mem_sumPairs {A : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ sumPairs A ↔ (a ∈ A ∧ b ∈ A) ∧ a ≤ b := by
  simp [sumPairs]

theorem card_strictPairs (A : Finset ℕ) : (strictPairs A).card = A.card.choose 2 :=
  card_product_filter_lt (s := A)

/-- Adding the diagonal contributes exactly one additional pair per element. -/
theorem card_sumPairs (A : Finset ℕ) : (sumPairs A).card = (A.card + 1).choose 2 := by
  have split : sumPairs A = A.diag ∪ strictPairs A := by
    ext ⟨a, b⟩
    simp only [sumPairs, strictPairs, mem_filter, mem_product, mem_union, mem_diag]
    grind
  have disj : Disjoint A.diag (strictPairs A) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    exact (mem_strictPairs.mp hb).2.ne (mem_diag.mp ha).2
  rw [split, card_union_of_disjoint disj, diag_card, card_strictPairs,
    Nat.choose_succ_succ A.card 1, Nat.choose_one_right]

/-- Symmetrizing a Sidon identity recovers the summands up to interchange. -/
private theorem sum_unique {A : Finset ℕ} (h : IsSidon A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (h a ha b hb c hc d hd hab hcd he)
  · exact Or.inr (h a ha b hb d hd c hc hab hdc (by omega))
  · exact Or.inr (h b hb a ha c hc d hd hba hcd (by omega)).symm
  · exact Or.inl (h b hb a ha d hd c hc hba hdc (by omega)).symm

/-- Positive differences are injective precisely when unordered sums are injective.
A collision of differences rearranges to a collision of sums. In the converse
direction one compares the smaller summands of two sorted representations. -/
theorem sidon_iff_difference_injective (A : Finset ℕ) :
    IsSidon A ↔ Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (strictPairs A) := by
  constructor
  · intro h
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨⟨ha, hb⟩, hlt⟩ := mem_strictPairs.mp hab
    obtain ⟨⟨hc, hd⟩, hlt'⟩ := mem_strictPairs.mp hcd
    change b - a = d - c at he
    rcases sum_unique h ha hd hc hb (by omega) with ⟨rfl, rfl⟩ | ⟨heq, _⟩
    · rfl
    · omega
  · intro inj a ha b hb c hc d hd hab hcd he
    have smaller {x y z w : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
        (hzw : z ≤ w) (hs : x + y = z + w) : ¬x < z := by
      intro hxz
      have hwy : w < y := by omega
      have hp := mem_strictPairs.mpr ⟨⟨hx, hz⟩, hxz⟩
      have hq := mem_strictPairs.mpr ⟨⟨hw, hy⟩, hwy⟩
      have eq := inj hp hq (show z - x = y - w by omega)
      have : x = w := congrArg Prod.fst eq
      omega
    have h₁ := smaller ha hb hc hd hcd he
    have h₂ := smaller hc hd ha hb hab he.symm
    exact ⟨by omega, by omega⟩

/-- The positive differences actually realized by the marks of `A`. -/
def positiveDifferences (A : Finset ℕ) : Finset ℕ :=
  (strictPairs A).image fun p => p.2 - p.1

theorem card_positiveDifferences {A : Finset ℕ} (h : IsSidon A) :
    (positiveDifferences A).card = A.card.choose 2 := by
  rw [positiveDifferences, card_image_of_injOn (sidon_iff_difference_injective A |>.mp h),
    card_strictPairs]

private theorem differences_subset {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    positiveDifferences A ⊆ Icc 1 (N - 1) := by
  intro d hd
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hd
  obtain ⟨⟨ha, hb⟩, hlt⟩ := mem_strictPairs.mp hp
  obtain ⟨ha₁, _⟩ := mem_Icc.mp (hA ha)
  obtain ⟨_, hbN⟩ := mem_Icc.mp (hA hb)
  exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩

private theorem twice_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]

/-- Distinct positive differences occupy at most the `N - 1` available lengths. -/
theorem sidon_difference_bound {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (h : IsSidon A) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  have hc := card_le_card (differences_subset hA)
  rw [card_positiveDifferences h, Nat.card_Icc] at hc
  rw [← twice_choose_two]
  omega

/-- The counting bound is an equality exactly when every available length occurs. -/
theorem sidon_difference_equality_iff {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Icc 1 N) (h : IsSidon A) :
    A.card * (A.card - 1) = 2 * (N - 1) ↔
      positiveDifferences A = Icc 1 (N - 1) := by
  rw [← twice_choose_two, ← card_positiveDifferences h]
  constructor
  · intro he
    apply eq_of_subset_of_card_le (differences_subset hA)
    rw [Nat.card_Icc]
    omega
  · intro he
    rw [he, Nat.card_Icc]
    omega

/-- The sum map includes doubles and takes values in the interval from 2 to `2 * N`. -/
theorem sidon_sum_bound {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (h : IsSidon A) :
    A.card * (A.card + 1) / 2 ≤ 2 * N - 1 := by
  let sumPair (p : ℕ × ℕ) := p.1 + p.2
  have maps : Set.MapsTo sumPair (sumPairs A) (Icc 2 (2 * N) : Finset ℕ) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨⟨ha, hb⟩, _⟩ := mem_sumPairs.mp hp
    have ha' := mem_Icc.mp (hA ha)
    have hb' := mem_Icc.mp (hA hb)
    exact mem_Icc.mpr ⟨by dsimp [sumPair]; omega, by dsimp [sumPair]; omega⟩
  have inj : Set.InjOn sumPair (sumPairs A) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    obtain ⟨⟨ha, hb⟩, hab⟩ := mem_sumPairs.mp hp
    obtain ⟨⟨hc, hd⟩, hcd⟩ := mem_sumPairs.mp hq
    obtain ⟨rfl, rfl⟩ := h a ha b hb c hc d hd hab hcd he
    rfl
  have hc := card_le_card_of_injOn sumPair maps inj
  rw [card_sumPairs, Nat.choose_two_right, Nat.add_sub_cancel, Nat.card_Icc, mul_comm
    (A.card + 1) A.card] at hc
  omega

/-- The sum count fills its target interval exactly when there are at most two
positions and every position is marked. -/
theorem sidon_sum_equality_iff {A : Finset ℕ} {N : ℕ}
    (hA : A ⊆ Icc 1 N) (h : IsSidon A) :
    A.card * (A.card + 1) / 2 = 2 * N - 1 ↔ A = Icc 1 N ∧ N ≤ 2 := by
  constructor
  · intro he
    have hcard : A.card ≤ N := by simpa using card_le_card hA
    have hd := sidon_difference_bound hA h
    have hp := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self A.card)
    rw [he, Nat.mul_add, Nat.mul_one] at hp
    rw [Nat.mul_sub_one] at hd
    have small : A.card ≤ 2 := by
      by_contra! hk
      have := Nat.mul_le_mul_right A.card hk
      omega
    have size : A.card = N := by
      rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with hk | hk | hk
      all_goals rw [hk] at he ⊢
      all_goals omega
    exact ⟨eq_of_subset_of_card_le hA (by simp [size]), by omega⟩
  · rintro ⟨rfl, hN⟩
    rw [Nat.card_Icc]
    interval_cases N <;> decide

/-- A square bound valid also for the empty interval. -/
theorem sidon_square_bound {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (h : IsSidon A) :
    A.card ^ 2 ≤ 4 * N := by
  have hc := card_le_card hA
  rw [Nat.card_Icc] at hc
  have hd := sidon_difference_bound hA h
  rw [Nat.mul_sub_one] at hd
  rw [pow_two]
  omega

/-- Four marks in an interval of length seven realize all six positive lengths. -/
theorem four_mark_perfect_ruler :
    IsSidon {1, 2, 5, 7} ∧ positiveDifferences {1, 2, 5, 7} = Icc 1 6 := by
  constructor
  · unfold IsSidon
    decide
  · decide

/-- The sharp maximum cardinality on the interval from one through seven is four. -/
theorem sidon_seven_maximum :
    IsGreatest {k | ∃ A : Finset ℕ, A ⊆ Icc 1 7 ∧ IsSidon A ∧ A.card = k} 4 := by
  constructor
  · exact ⟨{1, 2, 5, 7}, by decide, four_mark_perfect_ruler.1, by decide⟩
  · rintro k ⟨A, hA, h, rfl⟩
    have hd := sidon_difference_bound hA h
    by_contra! hk
    have hprod := Nat.mul_le_mul (show 5 ≤ A.card by omega) (show 4 ≤ A.card - 1 by omega)
    omega

end Sidon

end DDF.FrontierDiscovery.RamseyDiagonalAndSidonSetExtremalBounds
