import FCNineCover.Seed

/-! # Certificate checker for two incident triples at the marked ninth point -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment ThreeProblems.FCDual

def twoAct (pos keep : Array (List Nat)) (blocks : List Nat) (w : Nat) : Bool :=
  let p := w / 131072
  let k := w / 2 % 65536
  valid 9 p && if w%2=0 then
      pos[k]?.any fun r => matchesRow 9 p blocks r false
    else keep[k]?.any fun r => decide ((unpack 9 r).card = 13) && matchesRow 9 p blocks r false

theorem twoAct_sound {pos keep : Array (List Nat)} {blocks : List Nat} {w : Nat}
    {H : Family (Fin 9)} (hs : unpack 9 blocks ⊆ H) (hc : H.card = 13)
    (bad : HasDeficientExtension H) (red : ∀ r ∈ pos, ¬HasDeficientExtension (unpack 9 r))
    (h : twoAct pos keep blocks w) : Covered H keep.toList := by
  let p := w/131072
  let k := w/2%65536
  obtain ⟨hv,hm⟩ := Bool.and_eq_true_iff.mp h
  have sub {r : List Nat} (hit : matchesRow 9 p blocks r false) :
      unpack 9 r ⊆ rename (permutation hv) H := by
    refine (matches_subset hv hit).trans ?_
    exact Finset.map_subset_map.mpr hs
  split at hm
  next _ =>
    change (pos[k]?.any _) = true at hm
    cases he : pos[k]? with
    | none => simp [he] at hm
    | some r =>
      rw [he] at hm
      exact False.elim (red r (Array.mem_of_getElem? he)
        (deficient_subset (sub hm) (deficient_rename (permutation hv) bad)))
  next _ =>
    change (keep[k]?.any _) = true at hm
    cases he : keep[k]? with
    | none => simp [he] at hm
    | some r =>
      rw [he] at hm
      obtain ⟨cnt,hit⟩ := Bool.and_eq_true_iff.mp hm
      refine ⟨r,by simpa using Array.mem_of_getElem? he,permutation hv,?_⟩
      exact Eq.symm (Finset.eq_of_subset_of_card_le (sub hit)
        (by rw [rename,Finset.card_map,hc,of_decide_eq_true cnt]))

def markWords (pool : Array Nat) (A : List Nat) (pos keep : Array (List Nat))
    (one two : Array Nat) : Bool :=
  let f := fun i : Nat => one[i]?.getD 0
  let indices := List.range pool.size
  indices.all (fun i => decide (f i = 0) || twoAct pos keep (vertex pool i :: A) (f i)) &&
    indices.all (fun i => indices.all (fun j =>
      decide (j ≤ i) || decide (f i ≠ 0) || decide (f j ≠ 0) ||
        twoAct pos keep (vertex pool i :: vertex pool j :: A) ((two[i*pool.size+j]?).getD 0)))

theorem apply_two {pool : Array Nat} (A : List Nat) (pos keep : Array (List Nat))
    (one two : Array Nat) (good : ∀ a∈A, a < 2^8)
    (pool_full : ∀ t : Finset (Fin 8), t.card = 3 →
      ∃ i < pool.size, maskSet 9 (vertex pool i) = markedBlock t)
    (red : ∀ r ∈ pos, ¬HasDeficientExtension (unpack 9 r))
    (verified : markWords pool A pos keep one two) : Augment13 A 2 keep.toList := by
  intro T ht ut H size _ bad
  obtain ⟨L,hL,len,live⟩ := choose_indices pool pool_full (B := unpack 8 A) ut
  rw [ht] at len
  rcases L with _ | ⟨i,L⟩
  · simp at len
  rcases L with _ | ⟨j,L⟩
  · simp at len
  have emp : L=[] := List.length_eq_zero_iff.mp (by simpa using len)
  subst L
  have hij : i<j := (List.pairwise_cons.mp (List.pairwise_lt_range.sublist hL)).1 j (by simp)
  have hmi : i ∈ List.range pool.size := hL.subset (by simp)
  have hmj : j ∈ List.range pool.size := hL.subset (by simp)
  have hbase {g} (hg : g ∈ A) : maskSet 9 g ∈ H := old_in_restore good T hg
  have ins (k : Nat) (hk : k ∈ [i,j]) : unpack 9 (vertex pool k :: A) ⊆ H := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp ha
    rcases List.mem_cons.mp hb with rfl | hb
    · exact live _ hk
    · exact hbase hb
  let word := fun k : Nat => one[k]?.getD 0
  obtain ⟨oneOK,twoOK⟩ := Bool.and_eq_true_iff.mp verified
  have test (k : Nat) (hk : k ∈ [i,j]) (hm : k ∈ List.range pool.size) (hn : word k ≠ 0) :
      Covered H keep.toList := by
    have act := List.all_eq_true.mp oneOK k hm
    have hz : decide (word k = 0) = false := decide_eq_false hn
    change (decide (word k = 0) || _) = true at act
    simp only [hz, Bool.false_or] at act
    exact twoAct_sound (ins k hk) size bad red act
  by_cases hi : word i = 0
  · by_cases hj : word j = 0
    · have act := List.all_eq_true.mp (List.all_eq_true.mp twoOK i hmi) j hmj
      have hle : ¬ j ≤ i := Nat.not_le.mpr hij
      change (decide (j ≤ i) || decide (word i ≠ 0) || decide (word j ≠ 0) || _) = true at act
      simp only [decide_eq_false hle, hi, hj, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at act
      apply twoAct_sound (w := (two[i*pool.size+j]?).getD 0) _ size bad red act
      intro a ha
      rw [unpack_cons] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact live i (by simp)
      · exact ins j (by simp) ha
    · exact test j (by simp) hmj hj
  · exact test i (by simp) hmi hi

end ThreeProblems.FCNineCover
