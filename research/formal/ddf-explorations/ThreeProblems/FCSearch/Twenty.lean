import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-!
# Twenty blocks on ten points

Every obstruction has a vertex of degree at most eight. At equality all degrees
are eight. A pair of maximum codegree then leaves a common eight-point family,
two lists of triples and a graph with a prescribed degree sequence.

The last theorem exposes the finite catalogue and survivor checks as hypotheses.
No output of an external program is used as a Lean proof.
-/

namespace ThreeProblems.FCSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 1000000

abbrev Blocks (n : ℕ) := Family (Fin n)

/-- Number of blocks containing two specified points. -/
def codegree {n : ℕ} (H : Blocks n) (x y : Fin n) : ℕ :=
  ((H.filter (x ∈ ·)).filter (y ∈ ·)).card

theorem codegree_comm {n : ℕ} (H : Blocks n) (x y : Fin n) :
    codegree H x y = codegree H y x := by
  simp only [codegree, Finset.filter_filter, and_comm]

/-- Deleting a point removes exactly the blocks counted by the codegree. -/
theorem degree_delete_add_codegree {n : ℕ} (H : Blocks (n+1)) (x : Fin (n+1)) (j : Fin n) :
    vertexDegree (deleteVertexFamily x H) j + codegree H x (x.succAbove j) =
      vertexDegree H (x.succAbove j) := by
  let y := x.succAbove j
  have hmatch : vertexDegree (deleteVertexFamily x H) j =
      ((H.filter (y ∈ ·)).filter (x ∉ ·)).card := by
    unfold vertexDegree
    symm
    apply Finset.card_bij (fun g _ => pullbackSet x g)
    · intro g hg
      simp only [Finset.mem_filter] at hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨hg.1.1, hg.2⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.1.2⟩⟩
    · intro g hg h hh he
      ext u
      by_cases hu : u = x
      · subst u
        simp [(Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp hh).2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hu
        have eq := congrArg (fun s : Finset (Fin n) => i ∈ s) he
        simpa [pullbackSet] using eq
    · intro s hs
      obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hs
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hj).2⟩,
        (Finset.mem_filter.mp hg).2⟩, rfl⟩
  rw [hmatch, codegree_comm, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := H.filter (y ∈ ·)) (x ∈ ·)

/-- Four classes relative to a pair. The fourth contains the edges of the
remaining graph, each still carrying the two marked points. -/
def neither (H : Blocks 10) (x y : Fin 10) := (H.filter (x ∉ ·)).filter (y ∉ ·)
def side (H : Blocks 10) (x y : Fin 10) := (H.filter (x ∈ ·)).filter (y ∉ ·)
def both (H : Blocks 10) (x y : Fin 10) := (H.filter (x ∈ ·)).filter (y ∈ ·)

private theorem partition (H : Blocks 10) (x y : Fin 10) :
    (neither H x y).card + (side H x y).card + (side H y x).card + (both H x y).card =
      H.card := by
  have h := Finset.card_filter_add_card_filter_not (s := H) (x ∈ ·)
  have ha := Finset.card_filter_add_card_filter_not (s := H.filter (x ∈ ·)) (y ∈ ·)
  have hb := Finset.card_filter_add_card_filter_not (s := H.filter (x ∉ ·)) (y ∈ ·)
  have e : side H y x = (H.filter (x ∉ ·)).filter (y ∈ ·) := by
    ext g
    simp only [side, Finset.mem_filter]
    tauto
  rw [e]
  unfold neither side both
  omega

/-- A later graph edge consumes one unit of residual degree at each endpoint. -/
theorem degree_partition (H : Blocks 10) (x y z : Fin 10) :
    vertexDegree (neither H x y) z + vertexDegree (side H x y) z +
      vertexDegree (side H y x) z + vertexDegree (both H x y) z = vertexDegree H z := by
  simpa only [vertexDegree, neither, side, both, Finset.filter_filter, and_assoc,
    and_left_comm, and_comm] using partition (H.filter (z ∈ ·)) x y

/-- A regular instance is indexed by a maximum-codegree pair and its
eight-point deletion. The three other classes have fixed sizes. -/
structure PairProfile (H : Blocks 10) (x : Fin 10) (j : Fin 9) (c : ℕ) : Prop where
  regular : ∀ z, vertexDegree H z = 8
  maximal : ∀ u v, u ≠ v → codegree H u v ≤ c
  exact : codegree H x (x.succAbove j) = c
  lower : 3 ≤ c
  upper : c ≤ 7
  core : (deleteVertexFamily j (deleteVertexFamily x H)).card = 4 + c
  plain : (neither H x (x.succAbove j)).card = 4 + c
  left : (side H x (x.succAbove j)).card = 8 - c
  right : (side H (x.succAbove j) x).card = 8 - c
  residual : ∀ z, vertexDegree (both H x (x.succAbove j)) z =
    8 - (vertexDegree (neither H x (x.succAbove j)) z +
      vertexDegree (side H x (x.succAbove j)) z + vertexDegree (side H (x.succAbove j) x) z)

private theorem side_and_graph_degree (H : Blocks 10) (x y z : Fin 10) :
    vertexDegree (both H x y) z + vertexDegree (side H x y) z = codegree H x z := by
  simpa only [vertexDegree, both, side, codegree, Finset.filter_filter, and_assoc,
    and_comm, and_left_comm] using
      Finset.card_filter_add_card_filter_not (s := (H.filter (x ∈ ·)).filter (z ∈ ·)) (y ∈ ·)

/-- The lower degree cuts in the core and side searches follow from the
maximum codegree. They do not impose any regularity on the core itself. -/
theorem PairProfile.degree_cuts {H : Blocks 10} {x : Fin 10} {j : Fin 9} {c : ℕ}
    (p : PairProfile H x j c) (z : Fin 10) (hx : x ≠ z) (hy : x.succAbove j ≠ z) :
    let y := x.succAbove j
    let b := vertexDegree (neither H x y) z
    8 ≤ b + 2*c ∧ 8 ≤ b + vertexDegree (side H x y) z + c ∧
      8 ≤ b + vertexDegree (side H y x) z + c := by
  let y := x.succAbove j
  have same : both H y x = both H x y := by
    ext g
    simp only [both, Finset.mem_filter]
    tauto
  have ha := side_and_graph_degree H x y z
  have hb := side_and_graph_degree H y x z
  rw [same] at hb
  have ax := p.maximal x z hx
  have ay := p.maximal y z hy
  have ht := degree_partition H x y z
  rw [p.regular] at ht
  dsimp only
  change 8 ≤ vertexDegree (neither H x y) z + 2*c ∧
    8 ≤ vertexDegree (neither H x y) z + vertexDegree (side H x y) z + c ∧
    8 ≤ vertexDegree (neither H x y) z + vertexDegree (side H y x) z + c
  omega


/-- Equality in the four-uniform average-degree bound forces regularity. -/
theorem regular_of_min_eight (H : Blocks 10) (hU : FourUniform H) (h20 : H.card = 20)
    (h : ∀ u, 8 ≤ vertexDegree H u) : ∀ z, vertexDegree H z = 8 := by
  intro z
  refine le_antisymm ?_ (h z)
  by_contra! hz
  have hlt : (∑ _ : Fin 10, 8 : ℕ) < ∑ u : Fin 10, vertexDegree H u :=
    Finset.sum_lt_sum (fun u _ => h u) ⟨z, Finset.mem_univ _, hz⟩
  simp [(fourUniform_degree_sum_and_min_degree H hU).1, h20] at hlt

theorem regular_pair (H : Blocks 10) (hU : FourUniform H) (h20 : H.card = 20)
    (h : ∀ z, vertexDegree H z = 8)
    (bound : ∀ x : Fin 10, ∀ j : Fin 9,
      (deleteVertexFamily j (deleteVertexFamily x H)).card ≤ 11) :
    ∃ x j c, PairProfile H x j c := by
  let f : Fin 10 × Fin 9 → ℕ := fun p => codegree H p.1 (p.1.succAbove p.2)
  obtain ⟨⟨x, j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let y := x.succAbove j
  let c := codegree H x y
  have hmax : ∀ u v, u ≠ v → codegree H u v ≤ c := by
    intro u v huv
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq huv.symm
    exact hm (u, k) (Finset.mem_univ _)
  obtain ⟨hx, hxU, _⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  have h12 : (deleteVertexFamily x H).card = 12 := by rw [hx, h20, h]
  obtain ⟨k, _, hk⟩ :=
    (fourUniform_degree_sum_and_min_degree _ (hxU hU)).2 (by decide)
  have hp := degree_delete_add_codegree H x k
  rw [h] at hp
  have hm' := hmax x (x.succAbove k) (Fin.succAbove_ne x k).symm
  have hlo : 3 ≤ c := by omega
  have hd := degree_delete_add_codegree H x j
  rw [h] at hd
  change vertexDegree _ _ + c = 8 at hd
  have hc := (subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)).1
  have hcore : (deleteVertexFamily j (deleteVertexFamily x H)).card = 4 + c := by omega
  have hhi : c ≤ 7 := by have := bound x j; omega
  have sideCard : ∀ a b, codegree H a b + (side H a b).card = 8 := by
    intro a b
    rw [← h a]
    exact Finset.card_filter_add_card_filter_not (s := H.filter (a ∈ ·)) (b ∈ ·)
  have hl : (side H x y).card = 8 - c := by
    have h' := sideCard x y
    change c + _ = 8 at h'
    omega
  have hr : (side H y x).card = 8 - c := by
    have h' := sideCard y x
    rw [codegree_comm] at h'
    change c + _ = 8 at h'
    omega
  refine ⟨x, j, c, h, hmax, rfl, hlo, hhi, hcore, ?_, hl, hr, ?_⟩
  · have pe := partition H x y
    change _ + (side H x y).card + (side H y x).card + c = H.card at pe
    change (neither H x y).card = 4 + c
    omega
  · intro z
    have he := degree_partition H x (x.succAbove j) z
    rw [h] at he
    omega

/-- Untrusted filters can keep extra rows. Their required properties are
coverage of obstructions and the two numerical cutoffs. The nine-point
filter is used only for deletions retaining at least thirteen blocks. -/
structure Screens where
  seven : Blocks 7 → Prop
  eight : Blocks 8 → Prop
  nine : Blocks 9 → Prop
  cover7 : ∀ G, FourUniform G → HasStrictSeparator G → seven G
  cover8 : ∀ G, FourUniform G → HasStrictSeparator G → eight G ∧ G.card ≤ 11
  cover9 : ∀ G, FourUniform G → HasStrictSeparator G → 13 ≤ G.card → nine G ∧ G.card ≤ 15

def Passes (D : Screens) (H : Blocks 10) : Prop :=
  ∀ x : Fin 10, ∀ j : Fin 9,
    let B := deleteVertexFamily j (deleteVertexFamily x H)
    D.eight B ∧ ∀ k : Fin 8, D.seven (deleteVertexFamily k B)

def LowDegree (D : Screens) (H : Blocks 10) : Prop :=
  ∃ x, (∀ u, vertexDegree H x ≤ vertexDegree H u) ∧
    5 ≤ vertexDegree H x ∧ vertexDegree H x ≤ 7 ∧
    (deleteVertexFamily x H).card = 20 - vertexDegree H x ∧
    D.nine (deleteVertexFamily x H)

/-- This split justifies using only 13, 14 and 15 blocks in the first
augmentation. The regular branch starts from seven to eleven blocks on eight
points. Every seven-point and eight-point restriction must pass its filter. -/
theorem degree_split (D : Screens) (H : Blocks 10) (hU : FourUniform H) (h20 : H.card = 20)
    (hs : HasStrictSeparator H) :
    Passes D H ∧ (LowDegree D H ∨ ∃ x j c, PairProfile H x j c) := by
  have facts : ∀ x : Fin 10, ∀ j : Fin 9,
      let B := deleteVertexFamily j (deleteVertexFamily x H)
      (D.eight B ∧ B.card ≤ 11) ∧ ∀ k : Fin 8, D.seven (deleteVertexFamily k B) := by
    intro x j
    obtain ⟨_, ux, sx⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    obtain ⟨_, uj, sj⟩ :=
      subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)
    refine ⟨D.cover8 _ (uj (ux hU)) (sj (sx hs)), fun k => ?_⟩
    obtain ⟨_, uk, sk⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 k
      (deleteVertexFamily j (deleteVertexFamily x H))
    exact D.cover7 _ (uk (uj (ux hU))) (sk (sj (sx hs)))
  refine ⟨fun x j => ⟨(facts x j).1.1, (facts x j).2⟩, ?_⟩
  obtain ⟨x, hx, havg⟩ := (fourUniform_degree_sum_and_min_degree H hU).2 (by decide)
  by_cases hlow : vertexDegree H x ≤ 7
  · obtain ⟨hc, hu, hsep⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    obtain ⟨h9, h15⟩ := D.cover9 _ (hu hU) (hsep hs) (by omega)
    exact Or.inl ⟨x, hx, by omega, hlow, by omega, h9⟩
  · have hreg := regular_of_min_eight H hU h20 (fun z => by have := hx z; omega)
    exact Or.inr (regular_pair H hU h20 hreg (fun x j => (facts x j).1.2))

def relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (H : Blocks n) : Blocks n :=
  H.map e.finsetCongr.toEmbedding

/-- Strict separators transport under the permutations used in enumeration. -/
theorem separator_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) {H : Blocks n}
    (hs : HasStrictSeparator H) : HasStrictSeparator (relabel e H) := by
  obtain ⟨t, B, m, st, hn⟩ := hs
  refine ⟨t, fun i => relabel e (B i), m, ?_, ?_⟩
  · intro i
    have closed {A : Blocks n} (h : ∀ u ∈ B i, ∀ v ∈ A, u ∪ v ∈ B i) :
        ∀ u ∈ relabel e (B i), ∀ v ∈ relabel e A, u ∪ v ∈ relabel e (B i) := by
      intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_map.mpr ⟨p ∪ q, h p hp q hq, Finset.map_union ..⟩
    exact ⟨closed (st i).1, closed (st i).2⟩
  · intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    have row (i : Fin t) : frequencyRow (relabel e (B i)) (e x) = frequencyRow (B i) x := by
      change (∑ s ∈ relabel e (B i), if e x ∈ s then (1 : ℤ) else -1) =
        ∑ s ∈ B i, if x ∈ s then (1 : ℤ) else -1
      simp [relabel]
    simpa only [row] using hn x

/-- The survivor file is allowed to contain repeated isomorphism types. -/
def Represents (R : Finset (Blocks 10)) (H : Blocks 10) : Prop :=
  ∃ e : Equiv.Perm (Fin 10), relabel e H ∈ R

/-- Exact threshold conditional on three finite checks. The two generation
hypotheses concern all families passing the local filters, independently of
whether the ten-point family admits a strict separator. -/
theorem exact_of_screened_survivors (D : Screens) (R : Finset (Blocks 10))
    (augment : ∀ H, FourUniform H → H.card = 20 → Passes D H → LowDegree D H → Represents R H)
    (join : ∀ H, FourUniform H → H.card = 20 → Passes D H →
      (∃ x j c, PairProfile H x j c) → Represents R H)
    (positive : ∀ K ∈ R, ¬ PoonenNonFC K) :
    fcFour 10 = 20 := by
  obtain ⟨_, _, _, _, _, _, _, h20, _⟩ := frankl_fc4_10_ge_20_and_recurrence_lifts
  refine le_antisymm ?_ h20
  rw [fc_four_forcing_threshold]
  intro G hU hcard hdef
  obtain ⟨H, hsub, hc⟩ := Finset.exists_subset_card_eq hcard
  have hu : FourUniform H := fun g hg => hU g (hsub hg)
  have hs := subfamily_and_vertex_deletion_preserve_nonFC.1 hsub
    ((deficient_extension_iff_strict_separator G).mp hdef)
  obtain ⟨hpass, hcases⟩ := degree_split D H hu hc hs
  obtain ⟨e, he⟩ := hcases.elim (augment H hu hc hpass) (join H hu hc hpass)
  exact positive _ he ((poonen_nonFC_iff_strict_separator _).mpr (separator_relabel e hs))

#print axioms degree_split
#print axioms regular_pair
#print axioms PairProfile.degree_cuts
#print axioms exact_of_screened_survivors

end ThreeProblems.FCSearch
