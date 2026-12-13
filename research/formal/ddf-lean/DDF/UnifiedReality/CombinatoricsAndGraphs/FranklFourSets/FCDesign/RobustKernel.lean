import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.SignedCore
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.FactoredTables

/-! Signed flow certificates for an arbitrary integer contribution on each subset. -/

namespace FCDesign.RobustKernel

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def row {n : ℕ} {A : List ℕ} (q : Finset (Fin n) → ℤ) (x : Test n A) : ℤ :=
  ∑ s ∈ x.1, q s

theorem masked_row {n : ℕ} {A : List ℕ} (q : Finset (Fin n) → ℤ) (x : Test n A) :
    dot (2^n) (fun i => q (maskSet n i)) (bitValue (member x)) = row q x := by
  unfold dot
  calc
    _ = ∑ i ∈ Finset.range (2^n), if maskSet n i ∈ x.1 then q (maskSet n i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      by_cases hit : maskSet n i ∈ x.1 <;> simp [member,bitValue,h,hit]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ s : Finset (Fin n), if s ∈ x.1 then q s else 0 :=
          Equiv.sum_comp (Equiv.ofBijective _ (maskSet_bijective n)) _
        _ = _ := by rw [← Finset.sum_filter]; simp [row]

theorem move_row {n : ℕ} {A : List ℕ} {ctx : Decisions} {x : Test n A} {r : ℤ}
    {st st' : Balance} {v : ℕ} (hx : Fits ctx (member x))
    (h : lower (2^n) (member x) r st)
    (ok : move (2^n) (maskOf A) ctx st v = some st') :
    lower (2^n) (member x) r st' := by
  let N := 2^n
  let a := v%N
  let u := v/N%N
  let k := v/N/N
  let s := k%2 == 1
  let b := if s then u else a ||| u
  let hflow : ℤ := (k/2 : ℕ)
  let allowed := if s then ctx.no.testBit a || ctx.yes.testBit b
                 else (maskOf A).testBit u || ctx.yes.testBit u
  change (if a < N ∧ b < N ∧ allowed = true then
    some ⟨st.value + hflow*(price a-price b), st.bound+hflow⟩ else none) = some st' at ok
  split at ok
  next hg =>
    obtain ⟨ha,hb,guard⟩ := hg
    cases ok
    have step (hit : member x a = true) : member x b = true := by
      cases hs : s with
      | true =>
        simp [allowed,hs] at guard
        rcases guard with neg | pos
        · exact (by simpa [hit] using hx.2 a neg : False).elim
        · exact hx.1 _ pos
      | false =>
        have e : b = a ||| u := by simp [b,hs]
        rw [e] at hb ⊢
        exact (test_model n A [] ctx x hx).join a u ha hb hit (by simpa [allowed,hs,spec] using guard)
    obtain ⟨f,lim,val,score⟩ := h
    refine ⟨advance f a b hflow, ?_, ?_, ?_⟩
    · intro i hi
      have hi' := abs_le.mp (lim i hi)
      have nn : 0 ≤ hflow := Int.natCast_nonneg _
      rw [abs_le]
      simp only [advance]
      split <;> split <;> omega
    · rw [dot_advance ha hb,val]
    · rw [dot_advance ha hb]
      have diff : bitValue (member x) a ≤ bitValue (member x) b := by
        cases h1 : member x a with
        | true => simp [bitValue,h1,step h1]
        | false => cases h2 : member x b <;> simp [bitValue,h1,h2]
      have nn : 0 ≤ hflow := Int.natCast_nonneg _
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr diff))).trans score
  next => contradiction

theorem moves_row {n : ℕ} {A : List ℕ} {ctx : Decisions} {x : Test n A} {r : ℤ}
    {st st' : Balance} {vs : List ℕ} (hx : Fits ctx (member x))
    (h : lower (2^n) (member x) r st)
    (ok : runMoves (2^n) (maskOf A) ctx st vs = some st') :
    lower (2^n) (member x) r st' := by
  induction vs generalizing st with
  | nil => cases ok; exact h
  | cons a vs ih =>
    simp only [runMoves, Option.bind_eq_some_iff] at ok
    obtain ⟨mid,hm,hn⟩ := ok
    exact ih (move_row hx h hm) hn

theorem relabel_row {n : ℕ} {A w : List ℕ} {p table : ℕ}
    (q : Finset (Fin n) → ℤ) (hn : 0 < n) (hg : groupOK n A w p = true)
    (ht : tableColumns n p table = true)
    (pres : ∀ i : Fin (2^n), q (maskSet n (readImage n table i)) = q (maskSet n i)) :
    Symmetric (2^n) (member (n := n) (A := A)) (row q) {}
      (fun _ => readImage n table) 0 := by
  obtain ⟨⟨hv,hm⟩,_⟩ := Bool.and_eq_true_iff.mp hg |>.imp_left Bool.and_eq_true_iff.mp
  let e := FCExact.Catalogue.permutation hv
  have hG : FCDual.rename e (maskFamily n A) = maskFamily n A := FCExact.Catalogue.matches_equal hv hm
  refine ⟨fun s _ => Nat.mod_lt _ (by positivity), ?_⟩
  intro x _
  have hy := FCDual.rename_stable e x.2
  rw [hG] at hy
  let y : Test n A := ⟨FCDual.rename e x.1, hy⟩
  refine ⟨y,root_fits y,?_,?_⟩
  · change (∑ s ∈ FCDual.rename e x.1, q s) = _
    rw [FCDual.rename,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro s _
    obtain ⟨i,hi⟩ := (maskSet_bijective n).2 (e.finsetCongr s)
    change maskSet n i.val = e.finsetCongr s at hi
    have he := FCExact.Catalogue.image_pull hv i.val
    have hpre := e.finsetCongr.injective (he.trans hi)
    have hp := pres i
    rw [tableColumns_sound hn ht i.isLt] at hp
    change q (maskSet n (FCExact.Catalogue.pull p i n)) = q (maskSet n i) at hp
    rw [hpre,hi] at hp
    exact hp.symm
  · intro s hs
    have hsmall : readImage n table s < 2^n := Nat.mod_lt _ (by positivity)
    change member y s = member x (readImage n table s)
    rw [tableColumns_sound hn ht hs]
    rw [tableColumns_sound hn ht hs] at hsmall
    simp only [member, hs, hsmall, ite_true]
    have he := FCExact.Catalogue.image_pull hv s
    change decide (maskSet n s ∈ FCDual.rename e x.1) = decide (maskSet n (FCExact.Catalogue.pull p s n) ∈ x.1)
    have membership : maskSet n s ∈ FCDual.rename e x.1 ↔
        maskSet n (FCExact.Catalogue.pull p s n) ∈ x.1 := by
      rw [← he]
      exact FCDual.mem_rename e x.1 _
    by_cases hit : maskSet n s ∈ FCDual.rename e x.1
    · simp [hit,membership.mp hit]
    · simp [hit,mt membership.mpr hit]

/-- The input table may have any integral per-subset score. Its values and
the action of each permutation are verified before accepting the tree. -/
theorem checked {n : ℕ} {A w group : List ℕ} {codes tables : ℕ → ℕ}
    {seed : Balance} {tr : TransferTree} (q : Finset (Fin n) → ℤ) (raw : ℕ → ℤ)
    (hn : 0 < n) (table : ∀ i : Fin (2^n), raw i = q (maskSet n i))
    (sym : fastGroup n A w group codes tables = true)
    (inv : ∀ p ∈ group, ∀ i : Fin (2^n), raw (readImage n (tables p) i) = raw i)
    (bound : ∀ i : Fin (2^n), |raw i| ≤ seed.bound)
    (value : dot (2^n) raw price = seed.value)
    (replay : (FCPositive.signedTableMachine n A tables).accept tr {} group seed = true) :
    ∀ B, StableTest (maskFamily n A) B → 0 ≤ ∑ s ∈ B, q s := by
  intro B hb
  let x : Test n A := ⟨B,hb⟩
  refine verifyTree_sound (N := 2^n) (act := fun p => readImage n (tables p))
    (bits := member) (row := row q)
    (inv := fun _ (y : Test n A) st => lower (2^n) (member y) (row q y) st)
    (change := runMoves (2^n) (maskOf A)) (leafOK := leafOK)
    (inState := fun _ st => st) (outState := fun _ st => st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hx h hm => moves_row hx h hm)
    (fun _ _ _ _ _ h hl => leaf_sound h hl) ?_ ?_ replay x (root_fits x)
  · intro p hp
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sym p hp)
    apply relabel_row q hn hg ht
    intro i
    let j : Fin (2^n) := ⟨readImage n (tables p) i,Nat.mod_lt _ (by positivity)⟩
    exact (table j).symm.trans ((inv p hp i).trans (table i))
  · intro y _
    refine ⟨raw, fun i hi => bound ⟨i,hi⟩,value, ?_⟩
    rw [← masked_row q y]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (· * bitValue (member y) j) (table ⟨j, Finset.mem_range.mp hj⟩)

end FCDesign.RobustKernel

