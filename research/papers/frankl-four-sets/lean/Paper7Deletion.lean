import Paper7Window
import ResidueTransfer
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Embedding
import Mathlib.Data.Finset.Preimage

/-!
Small deletion for the actual four-set threshold.

The prefix construction generalizes the private fiber and relabeling proofs in
DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.
Every nonempty prefix receives a full cube for the old tests, so the tail
balance is preserved exactly. The six-point data are from the six-point construction in the paper.
The combinatorial deletion input is stated separately at the end.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open PaperSeven.Lifting
open Paper7.Transfer

namespace Paper7Threshold.Deletion

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def signAt {α : Type} [DecidableEq α] (u : Finset α) (x : α) : ℤ :=
  if x ∈ u then 1 else -1

private theorem row_def {α : Type} [DecidableEq α] (B : Family α) (x : α) :
    frequencyRow B x = ∑ u ∈ B, signAt u x := rfl

private theorem full_row {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    frequencyRow (Finset.univ : Family α) x = 0 := by
  open scoped symmDiff in
  let flip : Finset α ≃ Finset α := (show Function.Involutive (fun s : Finset α => s ∆ {x}) from
    fun _ => symmDiff_symmDiff_cancel_right ..).toPerm
  have h (s : Finset α) : signAt (flip s) x = -signAt s x := by

    simp only [signAt, flip, Function.Involutive.toPerm, Equiv.coe_fn_mk, Finset.mem_symmDiff,
      Finset.mem_singleton, and_false, true_and, not_true_eq_false, false_or]
    split_ifs <;> simp_all
  have eq := flip.sum_comp (fun s => signAt s x)
  simp only [h, Finset.sum_neg_distrib] at eq
  rw [row_def]
  omega

private def flattenPair {P α : Type} : (Σ _ : Finset P, Finset α) ↪ Finset (P ⊕ α) where
  toFun u := u.1.disjSum u.2
  inj' := by
    rintro ⟨p,u⟩ ⟨q,v⟩ h
    obtain ⟨rfl,rfl⟩ := Finset.disjSum_inj.mp h
    rfl

private def fibers {P α : Type} [Fintype P] [DecidableEq P] (F : Finset P → Family α) : Family (P ⊕ α) :=
  (Finset.univ.sigma F).map flattenPair

private theorem mem_fibers {P α : Type} [Fintype P] [DecidableEq P] (F : Finset P → Family α)
    (s : Finset (P ⊕ α)) :
    s ∈ fibers F ↔ s.toRight ∈ F s.toLeft := by
  constructor
  · rintro h
    obtain ⟨⟨p,t⟩,ht,rfl⟩ := Finset.mem_map.mp h
    change (p.disjSum t).toRight ∈ F (p.disjSum t).toLeft
    simpa using (Finset.mem_sigma.mp ht).2
  · intro h
    exact Finset.mem_map.mpr ⟨⟨s.toLeft,s.toRight⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,
      Finset.toLeft_disjSum_toRight⟩

private theorem fibers_left {P α : Type} [Fintype P] [DecidableEq P] [DecidableEq α]
    (F : Finset P → Family α) (i : P) :
    frequencyRow (fibers F) (.inl i) = ∑ p, ((F p).card : ℤ) * signAt p i := by
  simp only [row_def,fibers,Finset.sum_map,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ t ∈ F p, if Sum.inl i ∈ p.disjSum t then (1:ℤ) else -1) = _
  simp [signAt]

private theorem fibers_right {P α : Type} [Fintype P] [DecidableEq P] [DecidableEq α]
    (F : Finset P → Family α) (x : α) :
    frequencyRow (fibers F) (.inr x) = ∑ p, frequencyRow (F p) x := by
  simp only [row_def,fibers,Finset.sum_map,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro t _
  change (if Sum.inr x ∈ p.disjSum t then (1:ℤ) else -1) = _
  simp [signAt]

private def singletons {α : Type} [Fintype α] := (Finset.univ : Finset α).map
  (⟨fun x => ({x} : Finset α), Finset.singleton_injective⟩ : α ↪ Finset α)

private def cubeSize (α : Type) [Fintype α] [DecidableEq α] : ℤ :=
  ((Finset.univ : Family α).card : ℤ)

private theorem cube_pos (α : Type) [Fintype α] [DecidableEq α] : 0 < cubeSize α := by
  unfold cubeSize
  exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty : (Finset.univ : Family α).Nonempty)

private def renameFamily {α β : Type} (e : α ≃ β) (G : Family α) : Family β :=
  G.map e.finsetCongr.toEmbedding

private theorem renamed_test {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {G B : Family α} (h : StableTest G B) : StableTest (renameFamily e G) (renameFamily e B) := by
  have join {U : Family α} (stable : ∀ u ∈ B, ∀ v ∈ U, u∪v ∈ B)
      (u) (hu : u ∈ renameFamily e B) (v) (hv : v ∈ renameFamily e U) :
      u∪v ∈ renameFamily e B := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨a∪b,stable _ ha _ hb,Finset.map_union ..⟩
  exact ⟨join h.1, join h.2⟩

private theorem renamed_row {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (B : Family α) (x : α) : frequencyRow (renameFamily e B) (e x) = frequencyRow B x := by
  simp [renameFamily, row_def, signAt]

private theorem label_separator {α I : Type} [DecidableEq α] [Fintype I] {n : ℕ} (e : α ≃ Fin n)
    {G : Family α} (B : I → Family α) (m : I → ℕ) (st : ∀ i, StableTest G (B i))
    (neg : ∀ x, ∑ i, (m i : ℤ)*frequencyRow (B i) x < 0) : HasStrictSeparator (renameFamily e G) := by
  let q := (Fintype.equivFin I).symm
  refine ⟨_,fun i => renameFamily e (B (q i)),fun i => m (q i),fun i => renamed_test e (st (q i)),?_⟩
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  simp only [renamed_row]
  rw [q.sum_comp (fun j => (m j : ℤ)*frequencyRow (B j) v)]
  exact neg v


variable {k n : ℕ}

private def header (n : ℕ) (A : Family (Fin k)) : Family (Fin k ⊕ Fin n) :=
  fibers fun p => if p ∈ A then Finset.univ else ∅

private def back (k : ℕ) (B : Family (Fin n)) : Family (Fin k ⊕ Fin n) :=
  fibers fun p => if p = ∅ then B else Finset.univ

private theorem mem_header (A : Family (Fin k)) (s : Finset (Fin k ⊕ Fin n)) :
    s ∈ header n A ↔ s.toLeft ∈ A := by
  rw [header, mem_fibers]
  split_ifs <;> simp_all

private theorem mem_back (B : Family (Fin n)) (s : Finset (Fin k ⊕ Fin n)) :
    s ∈ back k B ↔ (s.toLeft = ∅ → s.toRight ∈ B) := by
  rw [back,mem_fibers]
  split_ifs <;> simp_all

private theorem header_left (n : ℕ) (A : Family (Fin k)) (x : Fin k) :
    frequencyRow (header n A) (.inl x) = cubeSize (Fin n) * frequencyRow A x := by
  rw [header,fibers_left,row_def,Finset.mul_sum,← Finset.sum_ite_mem_eq A]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp [cubeSize]

private theorem header_right (A : Family (Fin k)) (x : Fin n) :
    frequencyRow (header n A) (.inr x) = 0 := by
  rw [header, fibers_right]
  apply Finset.sum_eq_zero
  intro p _
  split_ifs
  · exact full_row _
  · simp [row_def]

private theorem back_right (k : ℕ) (B : Family (Fin n)) (x : Fin n) :
    frequencyRow (back k B) (.inr x) = frequencyRow B x := by
  rw [back, fibers_right]
  rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin k)) (Finset.mem_univ _)]
  · simp
  · intro p _ ne
    rw [ite_eq_right ne, full_row]

private def choices (C I : Family (Fin k)) (G : Family (Fin n)) (p : Finset (Fin k)) :
    Family (Fin n) :=
  if p = ∅ then G else if p ∈ C then singletons else if p ∈ I then {∅} else ∅

private def attach (C I : Family (Fin k)) (G : Family (Fin n)) :=
  fibers (choices C I G)

private theorem shapes {C I : Family (Fin k)} {G : Family (Fin n)}
    {s : Finset (Fin k ⊕ Fin n)} (h : s ∈ attach C I G) :
    (s.toLeft = ∅ ∧ s.toRight ∈ G) ∨
    (s.toLeft ∈ C ∧ ∃ x, s.toRight = {x}) ∨
    (s.toLeft ∈ I ∧ s.toRight = ∅) := by
  have hs := (mem_fibers _ _).mp h
  unfold choices at hs
  split_ifs at hs with z c i
  · exact .inl ⟨z, hs⟩
  · obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hs
    exact .inr (.inl ⟨c,x,hx.symm⟩)
  · exact .inr (.inr ⟨i,Finset.mem_singleton.mp hs⟩)
  · exact (Finset.notMem_empty _ hs).elim

private theorem uniform_attach {C I : Family (Fin k)} {G : Family (Fin n)}
    (hc : ∀ c ∈ C, c.card = 3) (hi : FourUniform I) (hg : FourUniform G) :
    FourUniform (attach C I G) := by
  intro s hs
  rw [← Finset.card_toLeft_add_card_toRight]
  rcases shapes hs with ⟨z,g⟩ | ⟨c,x,hx⟩ | ⟨i,e⟩
  · simp [z,hg _ g]
  · simp [hx,hc _ c]
  · simp [e,hi _ i]

private theorem card_attach {C I : Family (Fin k)} (G : Family (Fin n))
    (hc : ∀ c ∈ C, c.card = 3) (hi : FourUniform I) :
    (attach C I G).card = G.card + C.card*n + I.card := by
  rw [attach, fibers, Finset.card_map, Finset.card_sigma]
  have each (p : Finset (Fin k)) :
      (choices C I G p).card = (if p = ∅ then G.card else 0) +
        (if p ∈ C then n else 0) + (if p ∈ I then 1 else 0) := by
    have a : p ∈ C → p.card = 3 := hc p
    have b : p ∈ I → p.card = 4 := hi p
    unfold choices
    split_ifs <;> simp_all [singletons]
    grind
  simp_rw [each]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem_eq C, Finset.sum_ite_mem_eq I]
  simp


private theorem header_stable {C I A : Family (Fin k)} (G : Family (Fin n))
    (h : StableTest (C ∪ I) A) : StableTest (attach C I G) (header n A) := by
  constructor
  · intro u hu v hv
    rw [mem_header, Finset.toLeft_union]
    exact h.1 _ ((mem_header _ _).mp hu) _ ((mem_header _ _).mp hv)
  · intro u hu g hg
    rw [mem_header, Finset.toLeft_union]
    have a := (mem_header _ _).mp hu
    rcases shapes hg with ⟨e,_⟩ | ⟨c,_⟩ | ⟨i,_⟩
    · simpa [e] using a
    · exact h.2 _ a _ (Finset.mem_union_left _ c)
    · exact h.2 _ a _ (Finset.mem_union_right _ i)

private theorem back_stable {C I : Family (Fin k)} {G B : Family (Fin n)}
    (h : StableTest G B) : StableTest (attach C I G) (back k B) := by
  constructor
  · intro u hu v hv
    rw [mem_back, Finset.toLeft_union, Finset.toRight_union, Finset.union_eq_empty]
    intro e
    exact h.1 _ ((mem_back _ _).mp hu e.1) _ ((mem_back _ _).mp hv e.2)
  · intro u hu g hg
    rw [mem_back, Finset.toLeft_union, Finset.toRight_union, Finset.union_eq_empty]
    intro e
    have b := (mem_fibers _ _).mp hg
    simp only [choices, e.2, ↓reduceIte] at b
    exact h.2 _ ((mem_back _ _).mp hu e.1) _ b

private def labels (k n : ℕ) : Fin k ⊕ Fin n ≃ Fin (n+k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm ..))

private theorem append_separator {C I : Family (Fin k)} {G : Family (Fin n)}
    (h : HasStrictSeparator (C ∪ I)) (g : HasStrictSeparator G) :
    HasStrictSeparator (renameFamily (labels k n) (attach C I G)) := by
  obtain ⟨u,A,a,ast,aneg⟩ := h
  obtain ⟨t,B,b,bst,bneg⟩ := g
  let d (j : Fin k) := ∑ i, (b i : ℤ)*frequencyRow (back k (B i)) (.inl j)
  let q := (∑ j, (d j).natAbs) + 1
  let tests : Fin u ⊕ Fin t → Family (Fin k ⊕ Fin n) :=
    Sum.elim (fun i => header n (A i)) (fun i => back k (B i))
  let weights : Fin u ⊕ Fin t → ℕ := Sum.elim (fun i => q*a i) b
  apply label_separator (labels k n) tests weights
  · rintro (i|i)
    · exact header_stable G (ast i)
    · exact back_stable (bst i)
  · rintro (j|x)
    · rw [Fintype.sum_sum_type]
      change (∑ i, ((q*a i : ℕ) : ℤ)*frequencyRow (header n (A i)) (.inl j)) + d j < 0
      have pref : (∑ i, ((q*a i : ℕ) : ℤ)*frequencyRow (header n (A i)) (.inl j)) =
          (q:ℤ)*cubeSize (Fin n)*(∑ i, (a i : ℤ)*frequencyRow (A i) j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [header_left,Nat.cast_mul]
        ring
      have le := Finset.single_le_sum (f := fun j => (d j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have hj : d j < (q : ℤ) := by dsimp [q]; have := @Int.le_natAbs (d j); omega
      have room := mul_le_mul_of_nonneg_left (show 1 ≤ cubeSize (Fin n) from cube_pos _) (Int.natCast_nonneg q)
      have nonneg : 0 ≤ (q : ℤ)*cubeSize (Fin n) := mul_nonneg (by omega) (cube_pos _).le
      have tight := mul_le_mul_of_nonneg_left (show (∑ i, (a i : ℤ)*frequencyRow (A i) j) ≤ -1
        by have neg := aneg j; omega) nonneg
      rw [pref]
      omega
    · rw [Fintype.sum_sum_type]
      change (∑ i, ((q*a i : ℕ) : ℤ)*frequencyRow (header n (A i)) (.inr x)) +
        (∑ i, (b i : ℤ)*frequencyRow (back k (B i)) (.inr x)) < 0
      simp only [header_right, mul_zero, Finset.sum_const_zero, zero_add, back_right]
      exact bneg x


/-- The maximum size in fcFour is attained by a genuine obstruction. -/
theorem maximum (n : ℕ) :
    ∃ G : Family (Fin n), FourUniform G ∧ HasDeficientExtension G ∧ fcFour n = G.card + 1 := by
  obtain ⟨m,hm⟩ : ∃ m, fcFour n = m + 1 := by unfold fcFour; exact ⟨_,rfl⟩
  have ex : ∃ G : Family (Fin n), FourUniform G ∧ m ≤ G.card ∧ HasDeficientExtension G := by
    by_contra bad
    have small : fcFour n ≤ m := by
      apply (fc_four_forcing_threshold n m).mpr
      exact fun G u l e => bad ⟨G,u,l,e⟩
    omega
  obtain ⟨G,u,l,e⟩ := ex
  have b : ¬ fcFour n ≤ G.card :=
    fun h => (fc_four_forcing_threshold n (fcFour n)).mp le_rfl G u h e
  exact ⟨G,u,e,by omega⟩

/-- Attach any separated system of triples and internal four-sets. -/
theorem lift (C I : Family (Fin k))
    (hc : ∀ c ∈ C, c.card = 3) (hi : FourUniform I)
    (h : HasStrictSeparator (C ∪ I)) (n : ℕ) :
    fcFour n + C.card*n + I.card ≤ fcFour (n+k) := by
  obtain ⟨G,hu,e,eq⟩ := maximum n
  have gs := (deficient_extension_iff_strict_separator G).mp e
  let H := renameFamily (labels k n) (attach C I G)
  have unif : FourUniform H := by
    intro u uh
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp uh
    simpa using uniform_attach hc hi hu s hs
  have size : H.card = G.card + C.card*n + I.card := by
    rw [show H = renameFamily (labels k n) (attach C I G) from rfl,
        renameFamily, Finset.card_map, card_attach G hc hi]
  have lower := threshold (show NonFCSize (n+k) H.card from
    ⟨H,unif,rfl,append_separator h gs⟩)
  omega

theorem unused (n : ℕ) : fcFour n ≤ fcFour (n+1) := by
  let C : Family (Fin 1) := ∅
  have sep : HasStrictSeparator (C ∪ C) := by
    refine ⟨1,fun _ => {∅},fun _ => 1,fun _ => ?_,fun x => ?_⟩
    · simp [StableTest,C]
    · simp [row_def,signAt]
  simpa [C] using lift C C (by simp [C]) (by simp [FourUniform,C]) sep n

/-- Prefix 123,124,356 with internal sets 1234 and 3456. -/
theorem six (n : ℕ) : fcFour n + 3*n + 2 ≤ fcFour (n+6) := by
  let C := blocks 6 [7,11,52]
  let I := blocks 6 [15,60]
  let basis (i : Fin 6) := (C ∪ I).filter (i ∈ ·)
  have sep : HasStrictSeparator (C ∪ I) := by
    refine ⟨6,fun i => pointTest i (basis i),costs [156,156,136,60,63,63],
      fun i => pointTest_stable _ _ _ ?_, ?_⟩
    · intro g hg gi
      exact ⟨g,Finset.mem_filter.mpr ⟨hg,gi⟩,le_rfl⟩
    · decide +kernel
  have step := lift C I (by decide +kernel) (by unfold FourUniform; decide +kernel) sep n
  rwa [show C.card = 3 by decide +kernel, show I.card = 2 by decide +kernel] at step

#print axioms lift
#print axioms six
#print axioms unused


/-- Count the members incident to at least one deleted label. -/
def touches (G : Family (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.filter fun g => ¬ Disjoint g A).card

/-- Restriction discards incident members and relabels untouched members.
The old deleted labels may occur as auxiliary points in the new witness. -/
theorem restriction {G : Family (Fin n)} (hu : FourUniform G)
    (hx : HasDeficientExtension G) (A : Finset (Fin n)) :
    G.card + 1 ≤ fcFour (n-A.card) + touches G A := by
  classical
  let m := n-A.card
  let alive : Finset (Fin n) := Aᶜ
  have c : Fintype.card ↥alive = m := by simp [alive, m]
  let iso : Fin m ≃ ↥alive := (Fintype.equivFinOfCardEq c).symm
  let e : Fin m ↪ Fin n := ⟨fun i => (iso i).val,fun _ _ h => iso.injective (Subtype.ext h)⟩
  let B : Family (Fin m) := Finset.univ.filter fun s => s.map e ∈ G
  have inc (s) (hs : s ∈ B) : s.map e ∈ G := (Finset.mem_filter.mp hs).2
  have bx := pullback_deficient e inc hx
  have bu : FourUniform B := by
    intro s hs
    simpa using hu _ (inc s hs)
  have lim : ¬ fcFour m ≤ B.card :=
    fun big => (fc_four_forcing_threshold m (fcFour m)).mp le_rfl B bu big bx
  let send : Finset (Fin m) ↪ Finset (Fin n) := ⟨Finset.map e, Finset.map_injective e⟩
  have sub : G.filter (fun g => Disjoint g A) ⊆ B.map send := by
    intro g hg
    obtain ⟨gG,d⟩ := Finset.mem_filter.mp hg
    let s := g.preimage e e.injective.injOn
    have eq : s.map e = g := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hi
      · intro hx
        have live : x ∈ alive := Finset.mem_compl.mpr (Finset.disjoint_left.mp d hx)
        obtain ⟨i,hi⟩ := iso.surjective ⟨x,live⟩
        have ei : e i = x := congrArg Subtype.val hi
        exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr (ei.symm ▸ hx),ei⟩
    have sb : s ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ gG⟩
    exact Finset.mem_map.mpr ⟨s,sb,eq⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_map] at le
  have split := G.card_filter_add_card_filter_not (fun g => Disjoint g A)
  change G.card + 1 ≤ fcFour m + (G.filter fun g => ¬ Disjoint g A).card
  omega


theorem lift4 (m : ℕ) : excess m ≤ excess (m+4) := by
  rw [signed_offset,signed_offset]
  exact_mod_cast (offset_mono (n := m) (m := m+4) (by omega) (by omega))

theorem lift6 (m : ℕ) : excess m - 10 ≤ excess (m+6) := by
  have h : (fcFour m : ℤ) + 3*(m : ℤ) + 2 ≤ (fcFour (m+6) : ℤ) := by exact_mod_cast six m
  unfold excess
  push_cast
  linarith

theorem lift1 (m : ℕ) : excess m + 2 - 2*(m:ℤ) ≤ excess (m+1) := by
  have h : (fcFour m : ℤ) ≤ (fcFour (m+1) : ℤ) := by exact_mod_cast unused m
  unfold excess
  push_cast
  linarith

#print axioms restriction
#print axioms lift6
#print axioms lift1


/-- Loss counts deleted members. The last alternative is the ordinary
component estimate, with extra saving in quarter-set units. -/
def Cost (n a loss extra : ℕ) : Prop :=
  (a = 4 ∧ loss ≤ 2*(n-4) + 1) ∨
  (a = 6 ∧ loss ≤ 3*(n-6) + 2) ∨
  (a = 8 ∧ loss ≤ 4*(n-8) + 1) ∨
  4*loss + (n-a)^2 + 3*n + 4 + extra ≤ n^2 + 3*(n-a)

/-- The combinatorial input. No values of the threshold occur in it. -/
def SmallDeletion (N : ℕ) (extra : ℕ → ℕ) : Prop :=
  ∀ n ≥ N, ∀ G : Family (Fin n), FourUniform G → HasDeficientExtension G →
    ∃ A : Finset (Fin n), 0 < A.card ∧ A.card ≤ 9 ∧
      Cost n A.card (touches G A) (extra n)

theorem transfer {N : ℕ} {extra : ℕ → ℕ} (big : 9 ≤ N)
    (del : SmallDeletion N extra) (n : ℕ) (hn : N ≤ n) :
    excess n ≤ excess (n-4) ∨ excess n ≤ excess (n-6) - 10 ∨
      ∃ m < n, excess n ≤ excess m - 4 - (extra n : ℤ) := by
  obtain ⟨G,hu,hx,maxG⟩ := maximum n
  obtain ⟨A,pos,_,cost⟩ := del n hn G hu hx
  have le := restriction hu hx A
  rw [← maxG] at le
  have he := offset_eq n
  have h0 := offset_eq (n-A.card)
  rw [signed_offset, signed_offset, signed_offset]
  rcases cost with ⟨a,l⟩ | ⟨a,l⟩ | ⟨a,l⟩ | l
  · left
    rw [a] at le h0
    have eq : n^2 = (n-4)^2 + 8*(n-4) + 16 := by
      calc
        _ = (n-4+4)^2 := congrArg (fun x : ℕ => x^2) (by omega)
        _ = _ := by ring
    omega
  · right; left
    rw [a] at le h0
    have eq : n^2 = (n-6)^2 + 12*(n-6) + 36 := by
      calc
        _ = (n-6+6)^2 := congrArg (fun x : ℕ => x^2) (by omega)
        _ = _ := by ring
    omega
  · left
    rw [a] at le h0
    have eq : n^2 = (n-8)^2 + 16*(n-8) + 64 := by
      calc
        _ = (n-8+8)^2 := congrArg (fun x : ℕ => x^2) (by omega)
        _ = _ := by ring
    have step : offset (n-8) ≤ offset (n-4) := offset_mono (by omega) (by omega)
    omega
  · right; right
    refine ⟨n-A.card, by omega, ?_⟩
    rw [signed_offset]
    omega


variable {N : ℕ} {extra : ℕ → ℕ}

/-- Every offset is dominated by one in the last four positions below N.
Even zero extra saving in the ordinary deletion is enough. -/
theorem last_four (big : 9 ≤ N) (del : SmallDeletion N extra) (n : ℕ) :
    ∃ t, N-4 ≤ t ∧ t < N ∧ excess n ≤ excess t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · let t := N-1 - ((N-1-n)%4)
      have tdef : t = N-1 - ((N-1-n)%4) := rfl
      exact ⟨t, by omega, by omega, stride excess lift4 (by omega) (by omega)⟩
    obtain ⟨m,hm,e⟩ : ∃ m < n, excess n ≤ excess m := by
      rcases transfer big del n (by omega) with h|h|⟨m,hm,h⟩
      · exact ⟨n-4,by omega,h⟩
      · exact ⟨n-6,by omega,by omega⟩
      · exact ⟨m,hm,by omega⟩
    obtain ⟨t,lo,hi,b⟩ := ih m hm
    exact ⟨t,lo,hi,e.trans b⟩

/-- The full affine saving is needed only for the explicit cutoff. -/
theorem affine (big : 9 ≤ N) (del : SmallDeletion N (fun n => 2*(n-N))) :
    Deletes excess N := by
  intro n hn
  rcases transfer big del n hn with h|h|⟨m,hm,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨m,hm,by omega⟩)

theorem permanent_from (big : 9 ≤ N) (del : SmallDeletion N (fun n => 2*(n-N)))
    (n : ℕ) (hn : 2*N-3 ≤ n) : ExactStep n := by
  have eq := multiplesPermanent lift4 lift6 lift1 big (affine big del) (actualSteps fcFour)
    (show 2*N < n+4 by omega)
  rw [Nat.add_sub_cancel, signed_offset, signed_offset] at eq
  exact (exactStep_iff n).mpr (by omega)

theorem starts_bounded (big : 9 ≤ N) (del : SmallDeletion N (fun n => 2*(n-N))) :
    ∃ z s : Fin 4 → ℕ, (∀ r, Sharp r (z r) (s r)) ∧ ∀ r, s r ≤ 2*N := by
  obtain ⟨C,hC⟩ := bounded_iff_permanent.mpr ⟨_,permanent_from big del⟩
  obtain ⟨z,s,hs,_⟩ := stabilization hC
  refine ⟨z,s,hs,?_⟩
  intro r
  have cut := (permanent_iff hs _).mp (permanent_from big del)
  have b : s r ≤ Finset.univ.sup s := Finset.le_sup (f := s) (Finset.mem_univ r)
  unfold cutoff at cut
  omega

#print axioms transfer
#print axioms last_four
#print axioms permanent_from
#print axioms starts_bounded


def target (n : ℕ) : ℕ := candidate ⟨n%4, Nat.mod_lt _ (by decide)⟩

private theorem target_eq {m n : ℕ} (h : m%4=n%4) : target m = target n := by
  unfold target
  congr 1
  exact Fin.ext h

private theorem range_target (n : ℕ) : 8 ≤ target n ∧ target n ≤ 12 := by
  unfold target candidate
  split_ifs <;> omega

theorem four_targets (n : ℕ) :
    target n + target (n+1) + target (n+2) + target (n+3) = 40 := by
  have base : ∀ i : Fin 4, target i.val + target (i.val+1) +
      target (i.val+2) + target (i.val+3) = 40 := by decide
  rw [target_eq (m := n) (n := n%4) (by omega),
      target_eq (m := n+1) (n := n%4+1) (by omega),
      target_eq (m := n+2) (n := n%4+2) (by omega),
      target_eq (m := n+3) (n := n%4+3) (by omega)]
  exact base ⟨n%4, Nat.mod_lt _ (by decide)⟩

theorem target_lower (n : ℕ) (hn : 5 ≤ n) : target n ≤ offset n := by
  obtain ⟨five,sixL,seven,eight,_⟩ := PaperSeven.Lifting.smallLower
  have seeds : 10 ≤ offset 5 ∧ 10 ≤ offset 6 ∧ 12 ≤ offset 7 ∧ 8 ≤ offset 8 := by
    unfold offset
    norm_num
    omega
  let t := 5 + (n-5)%4
  have same : t%4 = n%4 := by unfold t; omega
  refine le_trans ?_ (offset_mono same (by unfold t; omega))
  rw [← target_eq same]
  have lo : 5 ≤ t := by unfold t; omega
  have hi : t ≤ 8 := by unfold t; omega
  generalize t = i at lo hi ⊢
  interval_cases i
  · exact seeds.1
  · exact seeds.2.1
  · exact seeds.2.2.1
  · exact seeds.2.2.2

theorem finite_targets (big : 9 ≤ N) (del : SmallDeletion N extra)
    (check : ∀ n, N-4 ≤ n → n < N → offset n ≤ target n) :
    ∀ n, offset n ≤ target n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < N
    · let t := N-1 - ((N-1-n)%4)
      have tdef : t = N-1 - ((N-1-n)%4) := rfl
      have same : n%4 = t%4 := by omega
      rw [target_eq same]
      exact (offset_mono same (by omega)).trans (check t (by omega) (by omega))
    have low := (range_target n).1
    rcases transfer big del n (by omega) with h | h | ⟨t,lt,h⟩
    · rw [signed_offset, signed_offset] at h
      rw [target_eq (m := n) (n := n-4) (by omega)]
      have := ih (n-4) (by omega)
      omega
    · rw [signed_offset, signed_offset] at h
      have := (ih (n-6) (by omega)).trans (range_target _).2
      omega
    · rw [signed_offset, signed_offset] at h
      have := (ih t lt).trans (range_target _).2
      omega


/-- Given the deletion lemma even without the affine bonus, the four
proposed constants and least indices reduce to a single finite inequality. -/
theorem finite_test (big : 9 ≤ N) (del : SmallDeletion N extra) :
    Proposed ↔ total (N-4) ≤ (N-4)^2 + 9 := by
  constructor
  · exact fun h => h.cofinal.all _
  · intro check
    let m := N-4
    have cover : ∀ n, N-4 ≤ n → n < N → offset n ≤ target n := by
      have b : total m ≤ m^2 + 9 := check
      have idn := window_identity m
      have sum := four_targets m
      have a0 := target_lower m (by unfold m; omega)
      have a1 := target_lower (m+1) (by unfold m; omega)
      have a2 := target_lower (m+2) (by unfold m; omega)
      have a3 := target_lower (m+3) (by unfold m; omega)
      intro n hn hi
      have cases : n = m ∨ n = m+1 ∨ n = m+2 ∨ n = m+3 := by unfold m; omega
      rcases cases with rfl|rfl|rfl|rfl <;> omega
    have bound := finite_targets big del cover
    apply proposed_iff.mpr
    intro n
    refine ⟨n,le_rfl,?_⟩
    have h0 := bound n
    have h1 := bound (n+1)
    have h2 := bound (n+2)
    have h3 := bound (n+3)
    have e := window_identity n
    have s := four_targets n
    omega

#print axioms target_lower
#print axioms finite_targets
#print axioms finite_test

end Paper7Threshold.Deletion
