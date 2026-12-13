import FCStructure.Core

/-!
# Exhaustive forced-pattern coverage on six points

The representative test is only a sufficient condition for an improving labeling.
The certified enumeration and the maximization argument prove completeness without
assuming the number of isomorphism classes.
-/

namespace ThreeProblems.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

abbrev Six := Fin 6
abbrev Blocks := Family Six

def relabel (e : Equiv.Perm Six) (H : Blocks) : Blocks := H.map e.finsetCongr.toEmbedding

theorem relabel_trans (e p : Equiv.Perm Six) (H : Blocks) :
    relabel p (relabel e H) = relabel (e.trans p) H := by
  unfold relabel
  rw [Finset.map_map]
  congr 1
  ext s x
  simp
  constructor
  · intro h
    exact ⟨_, h, by simp⟩
  · rintro ⟨a,ha,rfl⟩
    simpa using ha

theorem relabel_stable (e : Equiv.Perm Six) {G B : Blocks} (h : StableTest G B) :
    StableTest (relabel e G) (relabel e B) := by
  have join {U : Blocks} (hu : ∀ u ∈ B, ∀ v ∈ U, u ∪ v ∈ B)
      (u) (hu' : u ∈ relabel e B) (v) (hv' : v ∈ relabel e U) :
      u ∪ v ∈ relabel e B := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv'
    exact Finset.mem_map.mpr ⟨a ∪ b, hu _ ha _ hb, Finset.map_union ..⟩
  exact ⟨join h.1, join h.2⟩

theorem relabel_separator (e : Equiv.Perm Six) {H : Blocks} (h : HasStrictSeparator H) :
    HasStrictSeparator (relabel e H) := by
  obtain ⟨t,B,m,st,neg⟩ := h
  refine ⟨t,fun i => relabel e (B i),m,fun i => relabel_stable e (st i),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  have row (i : Fin t) : frequencyRow (relabel e (B i)) (e y) = frequencyRow (B i) y := by
    change (∑ s ∈ relabel e (B i), if e y ∈ s then (1 : ℤ) else -1) =
      ∑ s ∈ B i, if y ∈ s then (1 : ℤ) else -1
    simp [relabel]
  simp only [row]
  exact neg y

theorem relabel_mem (e : Equiv.Perm Six) (H : Blocks) (s : Finset Six) :
    s ∈ relabel e.symm H ↔ s.map e.toEmbedding ∈ H := by
  change s ∈ H.map e.finsetCongr.symm.toEmbedding ↔ e.finsetCongr s ∈ H
  simp

def indexCode (H : Blocks) := pack (fun i => decide (edge i ∈ H)) 15

theorem edge_table :
    (∀ i j : Fin 15, edge i.val = edge j.val → i = j) ∧
      (∀ s : Finset Six, s.card = 4 → ∃ i : Fin 15, edge i.val = s) := by
  decide +kernel

theorem decode_index (H : Blocks) (hu : FourUniform H) : pattern (indexCode H) = H := by
  ext s
  constructor
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hir,hib⟩ := Finset.mem_filter.mp hi
    rw [indexCode, pack_bit _ (Finset.mem_range.mp hir)] at hib
    exact of_decide_eq_true hib
  · intro hs
    obtain ⟨i,hi⟩ := edge_table.2 s (hu s hs)
    refine Finset.mem_image.mpr ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, hi⟩
    rw [indexCode, pack_bit _ i.isLt, hi]
    exact decide_eq_true hs

theorem code_tally (H : Blocks) (hu : FourUniform H) :
    tally (fun i => decide (edge i ∈ H)) 15 = H.card := by
  have h : ((Finset.range 15).filter fun i => decide (edge i ∈ H)).image edge = H := by
    ext s
    constructor
    · intro hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact of_decide_eq_true (Finset.mem_filter.mp hi).2
    · intro hs
      obtain ⟨i,hi⟩ := edge_table.2 s (hu s hs)
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt, by simp [hi, hs]⟩, hi⟩
  rw [tally_eq]
  have hinj : Set.InjOn edge
      (↑((Finset.range 15).filter fun i => decide (edge i ∈ H)) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact congrArg Fin.val (edge_table.1 ⟨i,hi'⟩ ⟨j,hj'⟩ he)
  exact (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card h)

def label (q : ℕ) (i : Six) : Six := ⟨digit q i.val % 6, Nat.mod_lt _ (by decide)⟩

theorem moves_spec : ∀ r ∈ moves,
    (∀ i j : Six, label r.1 i = label r.1 j → i = j) ∧
    (∀ i : Fin 15, digit r.2 i.val < 15 ∧
      (edge i.val).image (label r.1) = edge (digit r.2 i.val)) := by
  decide +kernel

theorem pack_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    pack f n = pack g n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [pack, pack, h i (by omega), ih (fun j hj => h j (by omega))]

theorem improvement {H : Blocks} {r : ℕ × ℕ} (hr : r ∈ moves)
    (h : improves (indexCode H) r.2 15 = true) :
    ∃ e : Equiv.Perm Six, indexCode H < indexCode (relabel e H) := by
  obtain ⟨h1,h2⟩ := moves_spec r hr
  let e : Equiv.Perm Six := Equiv.ofBijective (label r.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ => h1 _ _, rfl⟩)
  refine ⟨e.symm, ?_⟩
  have orig : pack (fun i => (indexCode H).testBit i) 15 = indexCode H :=
    pack_congr fun _ hi => pack_bit _ hi
  have moved : pack (fun i => (indexCode H).testBit (digit r.2 i)) 15 =
      indexCode (relabel e.symm H) := by
    apply pack_congr
    intro i hi
    obtain ⟨hl, he⟩ := h2 ⟨i,hi⟩
    change (edge i).image (label r.1) = edge (digit r.2 i) at he
    change digit r.2 i < 15 at hl
    have hm : (edge i).map e.toEmbedding = edge (digit r.2 i) := by
      rw [Finset.map_eq_image]
      exact he
    rw [indexCode, pack_bit _ hl]
    simp only [relabel_mem, hm]
  have ht := improves_sound h
  rw [orig, moved] at ht
  exact ht

/-- Compare a code to a relabeling only when all inspected bits are fixed.
The lower bits are still free down this part of the search. -/
def fixedImprovement (x q k : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => decide (k ≤ i) && decide (k ≤ digit q i) &&
    (if x.testBit (digit q i) == x.testBit i then fixedImprovement x q k i
     else x.testBit (digit q i))

theorem fixed_sound {x y q k n : ℕ}
    (h : fixedImprovement x q k n = true)
    (agree : ∀ j, k ≤ j → x.testBit j = y.testBit j) : improves y q n = true := by
  induction n with
  | zero => simp [fixedImprovement] at h
  | succ i ih =>
    simp only [fixedImprovement, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1,h2⟩,h3⟩ := h
    rw [improves, ← agree _ h1, ← agree _ h2]
    split <;> rename_i hh
    · rw [ite_eq_left hh] at h3
      exact ih h3
    · rw [ite_eq_right hh] at h3
      exact h3

def acceptList (L : List ℕ) (x : ℕ) : Bool :=
  moves.any (fun r => improves x r.2 15) || L.contains x

def prune (L : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, k, x => k != 0 || acceptList L x
  | i+1, k, x => decide (i+1 < k) ||
    (moves.any (fun r => fixedImprovement x r.2 (i+1) 15) ||
     (prune L i k x && (k == 0 || prune L i (k-1) (x ||| 2^i))))

theorem prune_sound {L : List ℕ} {n k x y : ℕ}
    (h : prune L n k x = true) (hw : tally (fun j => y.testBit j) n = k)
    (agree : ∀ j, n ≤ j → x.testBit j = y.testBit j)
    (clear : ∀ j, j < n → x.testBit j = false) : acceptList L y = true := by
  have hle (i : ℕ) : tally (fun j => y.testBit j) i ≤ i := by
    rw [tally_eq]
    simpa using Finset.card_filter_le (Finset.range i) (fun j => y.testBit j = true)
  induction n generalizing k x with
  | zero =>
    have he := Nat.eq_of_testBit_eq (fun j => agree j (Nat.zero_le j))
    simp [tally] at hw
    simpa [prune, ← hw, he] using h
  | succ i ih =>
    have hki := hle (i+1)
    rw [hw] at hki
    have hk : ¬ i+1 < k := by omega
    simp only [prune, hk, decide_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    rcases h with ha | h
    · obtain ⟨r,hr,hf⟩ := List.any_eq_true.mp ha
      rw [acceptList, Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨r,hr,fixed_sound hf agree⟩)
    rw [tally] at hw
    cases hy : y.testBit i
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, zero_add] at hw
      apply ih h.1 hw
      · intro j hj
        rcases hj.eq_or_lt with rfl | hlt
        · exact (clear _ (by omega)).trans hy.symm
        · exact agree j hlt
      · exact fun j hj => clear j (by omega)
    · simp only [hy, ↓reduceIte] at hw
      have hh := h.2.resolve_left (by omega)
      apply ih hh (by omega)
      · intro j hj
        rcases hj.eq_or_lt with rfl | hlt
        · simp [hy]
        · simp [hlt.ne, agree j hlt]
      · intro j hj
        simp [hj.ne', clear j (by omega)]

theorem all_masks_checked : prune representatives 15 7 0 = true := by decide +kernel

theorem check_index {W : Blocks} {k : ℕ} {L : List ℕ}
    (ok : prune L 15 k 0 = true) (hwu : FourUniform W) (hws : W.card = k) :
    acceptList L (indexCode W) = true := by
  apply prune_sound ok
  · rw [tally_eq, ← hws, ← code_tally W hwu, tally_eq]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [indexCode, pack_bit _ (Finset.mem_range.mp hi)]
  · intro j hj
    exact (Nat.zero_testBit j).trans (Nat.testBit_lt_two_pow
      ((pack_lt _ 15).trans_le (Nat.pow_le_pow_right (by decide) hj))).symm
  · simp



theorem representative_of_check {k : ℕ} {L : List ℕ} (ok : prune L 15 k 0 = true)
    (H : Blocks) (hu : FourUniform H) (hs : H.card = k) :
    ∃ (e : Equiv.Perm Six) (x : ℕ), x ∈ L ∧ relabel e H = pattern x := by
  classical
  obtain ⟨e,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm Six))
    (fun p => indexCode (relabel p H)) Finset.univ_nonempty
  let W := relabel e H
  have hwu : FourUniform W := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    change (a.map e.toEmbedding).card = 4
    rw [Finset.card_map]
    exact hu a ha
  have hws : W.card = k := by simp [W, relabel, hs]
  have hit := check_index ok hwu hws
  rw [acceptList, Bool.or_eq_true] at hit
  refine ⟨e, indexCode W, ?_, (decode_index W hwu).symm⟩
  rcases hit with ha | hb
  · obtain ⟨r,hr,him⟩ := List.any_eq_true.mp ha
    obtain ⟨p,hp⟩ := improvement hr him
    change indexCode (relabel e H) < indexCode (relabel p (relabel e H)) at hp
    rw [relabel_trans] at hp
    exact (hp.not_ge (he _ (Finset.mem_univ _))).elim
  · simpa using hb

theorem representative_exists (H : Blocks) (hu : FourUniform H) (hs : H.card = 7) :
    ∃ (e : Equiv.Perm Six) (x : ℕ), x ∈ representatives ∧ relabel e H = pattern x :=
  representative_of_check all_masks_checked H hu hs

end ThreeProblems.FCStructure
