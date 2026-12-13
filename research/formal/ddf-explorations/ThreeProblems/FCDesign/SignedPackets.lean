import FCDesign.RobustKernel
import FCBulk.PacketPieces

/-! Batched transfers for an arbitrary integer score on the subsets.
A batch started at zero certifies a nonpositive increment for every cut.
Adding its witness to the previous balance preserves the row inequality. -/

namespace FCDesign.SignedPackets

set_option linter.unusedSimpArgs false

open ThreeProblems ThreeProblems.FCDual ThreeProblems.FCDual.Residual ThreeProblems.FCBulk FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCDesign.RobustKernel

private def add (s t : Balance) : Balance := ⟨s.value+t.value,s.bound+t.bound⟩

private theorem add_lower {N : ℕ} {b : ℕ → Bool} {r z : ℤ} {s t : Balance}
    (one : lower N b r s) (two : lower N b z t) : lower N b (r+z) (add s t) := by
  obtain ⟨f,hf,hs,hr⟩ := one
  obtain ⟨g,hg,ht,hz⟩ := two
  have linear (k : ℕ → ℤ) : dot N (fun i => f i+g i) k = dot N f k + dot N g k := by
    simp only [dot,add_mul,Finset.sum_add_distrib]
  refine ⟨fun i => f i+g i,fun i hi => (abs_add_le _ _).trans (add_le_add (hf _ hi) (hg _ hi)),?_,?_⟩
  · exact (linear price).trans (congrArg₂ (·+·) hs ht)
  · exact (linear _).le.trans (add_le_add hr hz)

private theorem zero_lower {n : ℕ} {A : List ℕ} (x : Test n A) :
    lower (2^n) (member x) (cost [] x) ⟨0,0⟩ := by
  refine ⟨fun _ => 0,by simp,by simp [dot],?_⟩
  simp [dot,cost,FCStructure.share,pointWeight]

def batch (n gen : ℕ) (ctx : Decisions) (st : Balance) (vs : List Packet) : Option Balance :=
  (runPackets n gen ctx ⟨0,0⟩ vs).map (add st)

theorem batch_sound {n : ℕ} (hn : n≤10) {A : List ℕ} {ctx : Decisions} {x : Test n A}
    {r : ℤ} {st st' : Balance} {vs : List Packet} (hx : Fits ctx (member x))
    (base : lower (2^n) (member x) r st) (ok : batch n (maskOf A) ctx st vs = some st') :
    lower (2^n) (member x) r st' := by
  cases hb : runPackets n (maskOf A) ctx ⟨0,0⟩ vs with
  | none => simp [batch,hb] at ok
  | some t =>
    have h := runPackets_sound hn hx (zero_lower x) hb
    have shifted := add_lower base h
    simp only [batch,hb,Option.map_some,Option.some.injEq] at ok
    rw [← ok]
    simpa [cost,FCStructure.share,pointWeight] using shifted

def machine (n : ℕ) (A : List ℕ) (tables : ℕ → ℕ) : Machine Balance (List Packet) Unit :=
  ⟨2^n, fun p => readImage n (tables p), batch n (maskOf A),leafOK, fun _ st => st, fun _ st => st⟩

theorem checked {n : ℕ} {A w group : List ℕ} {codes tables : ℕ → ℕ}
    {seed : Balance} {tr : PacketTree} (q : Finset (Fin n) → ℤ) (raw : ℕ → ℤ)
    (hn : 0 < n) (small : n ≤ 10) (table : ∀ i : Fin (2^n), raw i = q (maskSet n i))
    (sym : fastGroup n A w group codes tables = true)
    (inv : ∀ p ∈ group, ∀ i : Fin (2^n), raw (readImage n (tables p) i) = raw i)
    (bound : ∀ i : Fin (2^n), |raw i| ≤ seed.bound) (value : dot (2^n) raw price = seed.value)
    (replay : (machine n A tables).accept tr {} group seed = true) :
    ∀ B, StableTest (maskFamily n A) B → 0 ≤ ∑ s ∈ B, q s := by
  intro B hb
  let x : Test n A := ⟨B,hb⟩
  refine verifyTree_sound (N := 2^n) (act := fun p => readImage n (tables p))
    (bits := member) (row := row q)
    (inv := fun _ (y : Test n A) st => lower (2^n) (member y) (row q y) st)
    (change := batch n (maskOf A)) (leafOK := leafOK)
    (inState := fun _ st => st) (outState := fun _ st => st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hx h hm => batch_sound small hx h hm)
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

#print axioms checked

end FCDesign.SignedPackets
