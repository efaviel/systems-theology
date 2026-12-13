import FCAsym.Quadratic
import FCDual.Embedding

/-!
# Mixed ranks in layered four-uniform families

Both pairs of a two-plus-two block may come from an overlapping collection
of pairs. The nine-petal theorem bounds the number of such blocks in terms
of the maximum number of pairs using any point. Directed three-plus-one
blocks can use a different triple family for every destination point.
-/

namespace FCDesign.Rank

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCAsym (Apart Bounded deg degree_capture degree_sum)
open Finset

variable {n : ℕ}
abbrev Blocks (n : ℕ) := Family (Fin n)

def opposite (G P : Blocks n) (p : Finset (Fin n)) : Blocks n :=
  P.filter fun q => Disjoint p q ∧ p ∪ q ∈ G

/-- A block joins two disjoint pairs from P. The pool may contain
many pairs incident to the same point. -/
def pairBlocks (G P : Blocks n) : Blocks n :=
  P.biUnion fun p => (opposite G P p).image (p ∪ ·)

theorem opposite_bound {G P : Blocks n} (hn : PoonenNonFC G)
    (pairs : ∀ p ∈ P, p.card = 2) (D : ℕ) (d : ∀ x, deg P x ≤ D)
    {p : Finset (Fin n)} (hp : p ∈ P) : (opposite G P p).card ≤ 8 * (D+1) := by
  let E := opposite G P p
  have sub : E ⊆ P := filter_subset _ _
  have bd : Bounded E 8 := by
    intro M mb ma
    by_contra! h
    obtain ⟨R,rs,rc⟩ := exists_subset_card_eq (show 9 ≤ M.card by omega)
    apply ninePetalFC (pairs _ hp) rc _ _ hn
    · intro q hq
      have hm := (mem_filter.mp (mb (rs hq)))
      exact ⟨pairs q hm.1,hm.2.1.symm,hm.2.2⟩
    · intro q hq r hr ne
      exact ma q (rs hq) r (rs hr) ne
  obtain ⟨S,sc,b⟩ := degree_capture (E := E) (fun q hq => pairs q (sub hq)) bd
  have bound : ∑ x ∈ S, deg E x ≤ ∑ _x ∈ S, D :=
    sum_le_sum fun x _ => (card_le_card (filter_subset_filter _ sub)).trans (d x)
  simp only [sum_const,nsmul_eq_mul] at bound
  calc
    E.card ≤ (∑ x ∈ S, deg E x) + 8 := b
    _ ≤ S.card * D + 8 := Nat.add_le_add_right bound _
    _ ≤ 8 * D + 8 := Nat.add_le_add_right (Nat.mul_le_mul_right D sc) _
    _ = 8 * (D+1) := by omega

/-- A quantitative bound for the entire pair-pool contribution. -/
theorem pair_bound {G P : Blocks n} (hn : PoonenNonFC G)
    (pairs : ∀ p ∈ P, p.card = 2) (D : ℕ) (d : ∀ x, deg P x ≤ D) :
    4*(pairBlocks G P).card ≤ 16*n*D*(D+1) := by
  have unit : ∑ x : Fin n, deg P x ≤ ∑ _x : Fin n, D :=
    sum_le_sum fun x _ => d x
  rw [degree_sum pairs (fun _ _ => subset_univ _)] at unit
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at unit
  have cap : (pairBlocks G P).card ≤ P.card*(8*(D+1)) := by
    apply (card_biUnion_le (s := P) (t := fun p => (opposite G P p).image (p ∪ ·))).trans
    calc
      _ ≤ ∑ _p ∈ P, 8*(D+1) := sum_le_sum fun p hp =>
        card_image_le.trans (opposite_bound hn pairs D d hp)
      _ = _ := by simp
  calc
    _ ≤ 4*(P.card*(8*(D+1))) := Nat.mul_le_mul_left _ cap
    _ = (P.card*2)*(16*(D+1)) := by ring
    _ ≤ (n*D)*(16*(D+1)) := Nat.mul_le_mul_right _ unit
    _ = _ := by ring

private theorem transfer {k : ℕ} {G : Blocks n} {H : Blocks k}
    (e : Fin k ↪ Fin n) (sub : ∀ s ∈ H, s.map e ∈ G) (hg : PoonenNonFC G) :
    PoonenNonFC H := by
  rw [poonen_nonFC_iff_strict_separator,← deficient_extension_iff_strict_separator] at hg ⊢
  exact ThreeProblems.FCDual.pullback_deficient e sub hg

variable {t : ℕ}
abbrev Idx (t : ℕ) := Fin t

/-- Each source-target pair can use different triples. The bound on their
number is automatic if that individual triple family is non-FC, by Pulaj's
three-set theorem. -/
def directed (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (F : (i j : Idx t) → Fin (w j) → Blocks (w i)) (i j : Idx t) : Blocks n :=
  univ.biUnion fun y : Fin (w j) => (F i j y).image fun s => insert (e j y) (s.map (e i))

private theorem directed_bound (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (F : (i j : Idx t) → Fin (w j) → Blocks (w i))
    (sparse : ∀ i j y, 2*(F i j y).card ≤ w i) (i j : Idx t) :
    2 * (directed w e F i j).card ≤ w i * w j := by
  have b : (directed w e F i j).card ≤ ∑ y : Fin (w j), (F i j y).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  calc
    _ ≤ 2 * ∑ y : Fin (w j), (F i j y).card := Nat.mul_le_mul_left _ b
    _ = ∑ y : Fin (w j), 2*(F i j y).card := by rw [mul_sum]
    _ ≤ ∑ _y : Fin (w j), w i := sum_le_sum fun y _ => sparse i j y
    _ = _ := by simp [Nat.mul_comm]

private theorem upper_weights (w : Idx t → ℕ) :
    2 * ∑ i, ∑ j, (if i < j then w i*w j else 0) ≤ (∑ i, w i)^2 := by
  let A i j := if i < j then w i * w j else 0
  have flip : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, (A i j + A j i) := by simp only [sum_add_distrib,flip,two_mul,A]
    _ ≤ ∑ i, ∑ j, w i*w j := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp [A,h,h.asymm]
      · simp [A]
      · simp [A,h,h.asymm,Nat.mul_comm]
    _ = _ := by simp_rw [← mul_sum]; rw [← sum_mul,pow_two]

/-- Cycles are allowed. Decide independently for each pair of layers
which supplies triples and which supplies single points. -/
def between (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (F : (i j : Idx t) → Fin (w j) → Blocks (w i)) (o : Idx t → Idx t → Bool) : Blocks n :=
  univ.biUnion fun i => univ.biUnion fun j =>
    if i < j then if o i j then directed w e F i j else directed w e F j i else ∅

private theorem between_bound (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (F : (i j : Idx t) → Fin (w j) → Blocks (w i)) (o : Idx t → Idx t → Bool)
    (sparse : ∀ i j y, 2*(F i j y).card ≤ w i) :
    4*(between w e F o).card ≤ (∑ i, w i)^2 := by
  let B (i j : Idx t) := if i < j then if o i j then directed w e F i j else directed w e F j i else ∅
  have cap : (between w e F o).card ≤ ∑ i, ∑ j, (B i j).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have small (i j : Idx t) : 2*(B i j).card ≤ if i < j then w i * w j else 0 := by
    dsimp [B]
    split
    · split
      · exact directed_bound w e F sparse i j
      · rw [Nat.mul_comm (w i)]; exact directed_bound w e F sparse j i
    · simp
  have sum : 2 * (∑ i, ∑ j, (B i j).card) ≤ ∑ i, ∑ j, if i < j then w i*w j else 0 := by
    simp_rw [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => small i j
  have upper := upper_weights w
  omega

/-- The four-sets generated wholly inside the individual layers. -/
def inside (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (H : (i : Idx t) → Blocks (w i)) : Blocks n :=
  univ.biUnion fun i => (H i).map (Finset.mapEmbedding (e i)).toEmbedding

private theorem inside_bound {G : Blocks n} (hn : PoonenNonFC G)
    (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n) (H : (i : Idx t) → Blocks (w i))
    (hu : ∀ i, FourUniform (H i)) (sub : ∀ i s, s ∈ H i → s.map (e i) ∈ G)
    (L : ℕ) (small : ∀ i, w i ≤ L) (total : ∑ i, w i ≤ n) :
    (inside w e H).card ≤ 18*L*n := by
  have z (i : Idx t) : (H i).card ≤ 18*L*(w i) := by
    have h := FCAsym.nonfc_four_bound (hu i) (transfer (e i) (sub i) hn)
    calc
      _ ≤ 18 * w i * (w i - 1) := h
      _ ≤ 18 * w i * L := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (small i))
      _ = _ := by ring
  calc
    _ ≤ ∑ i, ((H i).map (Finset.mapEmbedding (e i)).toEmbedding).card := card_biUnion_le
    _ = ∑ i, (H i).card := by simp only [card_map]
    _ ≤ ∑ i, (18*L)*(w i) := sum_le_sum fun i _ => z i
    _ = _ * ∑ i, w i := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ total

/-- An arbitrary union of the three rank types, including subfamilies of
their proposed products. Layer widths may differ. The orientations of
distinct pairs can form cycles. Pool pairs may be shared by many blocks. -/
theorem mixed_bound {G P : Blocks n} (hn : PoonenNonFC G)
    (w : Idx t → ℕ) (e : (i : Idx t) → Fin (w i) ↪ Fin n)
    (H : (i : Idx t) → Blocks (w i)) (F : (i j : Idx t) → Fin (w j) → Blocks (w i))
    (o : Idx t → Idx t → Bool)
    (hu : ∀ i, FourUniform (H i)) (sub : ∀ i s, s ∈ H i → s.map (e i) ∈ G)
    (sparse : ∀ i j y, 2*(F i j y).card ≤ w i)
    (pairs : ∀ p ∈ P, p.card = 2) (D : ℕ) (d : ∀ x, deg P x ≤ D)
    (L : ℕ) (small : ∀ i, w i ≤ L) (total : ∑ i, w i ≤ n)
    (cover : G ⊆ inside w e H ∪ between w e F o ∪ pairBlocks G P) :
    4*G.card ≤ n^2 + (72*L + 16*D*(D+1))*n := by
  have h1 := (card_le_card cover).trans (card_union_le _ _)
  have h2 := card_union_le (inside w e H) (between w e F o)
  have a := inside_bound hn w e H hu sub L small total
  have b := (between_bound w e F o sparse).trans (Nat.pow_le_pow_left total 2)
  have c := pair_bound hn pairs D d
  nlinarith only [h1,h2,a,b,c]

/-- If the maximum layer width and the square of the maximum pool degree
are sublinear in the ambient order, the limiting upper density is one
quarter. The premise on the error is also convenient for a finite bound. -/
theorem eventual_quarter {b L D : ℕ → ℕ}
    (cap : ∀ n, 4*b n ≤ n^2 + (72*L n + 16*D n*(D n+1))*n)
    (widths : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, (L n : ℝ) ≤ ε*n)
    (degrees : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ((D n : ℝ)*(D n+1)) ≤ ε*n) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, (b n : ℝ) / (n : ℝ)^2 ≤ 1/4 + ε := by
  intro ε pos
  obtain ⟨m,hm⟩ := widths (ε/36) (by positivity)
  obtain ⟨k,hk⟩ := degrees (ε/8) (by positivity)
  refine ⟨max m k + 1,fun n hn => ?_⟩
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have w := hm n (by omega)
  have d' := hk n (by omega)
  have c : 4*(b n : ℝ) ≤ (n : ℝ)^2 +
      (72*(L n : ℝ) + 16*(D n : ℝ)*(D n+1))*n := by exact_mod_cast cap n
  apply (div_le_iff₀ (sq_pos_of_pos npos)).mpr
  have budget : 72*(L n : ℝ) + 16*(D n : ℝ)*(D n+1) ≤ 4*ε*n := by linarith
  have bound := mul_le_mul_of_nonneg_right budget npos.le
  nlinarith only [c,bound]

end FCDesign.Rank
