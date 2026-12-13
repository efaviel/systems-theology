import FCSearch.Screen

/-!
# Clique exclusion by a checked branching certificate

The tape either cites a previously verified obstruction inside the selected
blocks or splits on the first remaining vertex. Each split reduces the list
length. A jump into any position is safe under the same induction bound.
-/

namespace ThreeProblems.FCSearch.Hyper

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual ThreeProblems.FCSearch.Clique ThreeProblems.FCSearch.Screen
open ThreeProblems.FCSearch.Augment

structure Cut where
  key : Nat
  ids : List Nat
  proof : Nat

def cutOK (db : Array Pattern) (n : Nat) (pool : Array Nat) (base : List Nat) (q : Cut) : Bool :=
  q.ids.all q.key.testBit && PackedWitness db n (q.ids.map (vertex pool) ++ base) q.proof

def tapeAt (tape : Array Nat) (i : Nat) : Nat :=
  (vertex tape (i/64) >>> (32*(i%64))) % 2^32

def replay (C : Anchor) (cuts : Array Cut) (tape : Array Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool
  | fuel,k,Y,pc,pool =>
    if pool.length < k then true else
    let w := tapeAt tape pc
    if w.testBit 0 then
      cuts[w/2]?.any fun q => (q.key &&& Y) == q.key
    else
      match fuel,k,pool with
      | f+1,j+1,x::xs =>
        replay C cuts tape f j (Y ||| 2^x) (pc+1) (xs.filter (pair C x)) &&
          replay C cuts tape f (j+1) Y (w/2) xs
      | _,_,_ => false

theorem bit_and_subset {a b : Nat} (h : (a &&& b) = a) {i : Nat} (hi : a.testBit i = true) :
    b.testBit i = true := by
  have hw := congrArg (fun v : Nat => v.testBit i) h
  simpa [Nat.testBit_and,hi] using hw

theorem replay_sound {C : Anchor} {cuts : Array Cut} {tape : Array Nat} {P : Nat → Prop}
    (bad : ∀ q ∈ cuts, (∀ i ∈ q.ids, P i) → False)
    (bits : ∀ q ∈ cuts, ∀ i ∈ q.ids, q.key.testBit i = true)
    {fuel k Y pc : Nat} {pool s : List Nat} (enough : pool.length ≤ fuel)
    (sub : s.Sublist pool) (card : s.length = k) (cl : s.Pairwise (fun a b => pair C a b = true))
    (hs : ∀ i ∈ s, P i) (hy : ∀ i, Y.testBit i = true → P i)
    (checked : replay C cuts tape fuel k Y pc pool = true) : False := by
  induction fuel generalizing k Y pc pool s with
  | zero =>
    obtain rfl : pool = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : s = [] := List.sublist_nil.mp sub
    subst k
    simp only [replay, List.length_nil, lt_self_iff_false, ↓reduceIte] at checked
    split at checked
    · rename_i h
      cases e : cuts[tapeAt tape pc / 2]? with
      | none => simp [e] at checked
      | some q =>
        simp only [e,Option.any_some,beq_iff_eq] at checked
        have hq := Array.mem_of_getElem? e
        exact bad q hq (fun i hi => hy i (bit_and_subset checked (bits q hq i hi)))
    · contradiction
  | succ f ih =>
    have qlen : ¬ pool.length < k := by rw [← card]; exact Nat.not_lt.mpr sub.length_le
    by_cases cut : (tapeAt tape pc).testBit 0 = true
    · have hit : (cuts[tapeAt tape pc / 2]?).any (fun q => (q.key &&& Y) == q.key) = true := by
        cases k <;> cases pool <;> simpa only [replay,qlen,cut,↓reduceIte] using checked
      cases e : cuts[tapeAt tape pc / 2]? with
      | none => simp [e] at hit
      | some q =>
        simp only [e,Option.any_some,beq_iff_eq] at hit
        have hq := Array.mem_of_getElem? e
        exact bad q hq (fun i hi => hy i (bit_and_subset hit (bits q hq i hi)))
    · cases s with
      | nil =>
        subst k
        cases pool <;> simp [replay, cut] at checked
      | cons a s =>
        cases pool with
        | nil => simp at sub
        | cons x xs =>
          subst k
          rw [replay] at checked
          simp only [qlen, cut, ↓reduceIte] at checked
          obtain ⟨take,skip⟩ := Bool.and_eq_true_iff.mp checked
          have tailLen : xs.length ≤ f := by simpa using enough
          cases sub with
          | cons _ h => exact ih tailLen h rfl cl hs hy skip
          | cons_cons _ h =>
            obtain ⟨edges,hcl⟩ := List.pairwise_cons.mp cl
            have keep : s.filter (pair C a) = s := List.filter_eq_self.mpr edges
            have sub' : s.Sublist (xs.filter (pair C a)) := keep ▸ h.filter (pair C a)
            apply ih ((List.length_filter_le _ _).trans tailLen) sub' rfl hcl
              (fun i hi => hs i (List.mem_cons_of_mem _ hi)) _ take
            intro i hi
            simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
            rcases hi with hi | rfl
            · exact hy i hi
            · exact hs a List.mem_cons_self

structure Record where
  anchor : Anchor
  cuts : Array Cut
  tape : Array Nat

def check (db : Array Pattern) (n d : Nat) (pool : Array Nat) (r : Record) : Bool :=
  checkSingles db n pool r.anchor && checkPairs db n pool r.anchor &&
    r.cuts.all (cutOK db n pool r.anchor.base) &&
    replay r.anchor r.cuts r.tape pool.size d 0 0 ((List.range pool.size).filter r.anchor.allowed.testBit)

theorem sound {db : Array Pattern} {n d : Nat} {pool : Array Nat} {r : Record}
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (checked : check db n d pool r = true) {H : Family (Fin n)}
    (base : ∀ a ∈ r.anchor.base, maskSet n a ∈ H)
    {s : List Nat} (sub : s.Sublist (List.range pool.size)) (len : s.length = d)
    (chosen : ∀ i ∈ s, maskSet n (vertex pool i) ∈ H) : ¬ HasDeficientExtension H := by
  intro deficient
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨singles,pairs⟩,certs⟩,run⟩ := checked
  obtain ⟨sub',cl⟩ := subclique positive singles pairs base sub chosen deficient
  have coks (q : Cut) (hq : q ∈ r.cuts) :
      q.ids.all q.key.testBit = true ∧
      PackedWitness db n (q.ids.map (vertex pool) ++ r.anchor.base) q.proof = true := by
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hq
    exact Bool.and_eq_true_iff.mp (Array.all_eq_true.mp certs i hi)
  have bad (q : Cut) (hq : q ∈ r.cuts) (all : ∀ i ∈ q.ids, maskSet n (vertex pool i) ∈ H) : False := by
    apply packed_excludes positive (coks q hq).2 (fun a ha => ?_) deficient
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact all i hi
    · exact base a ha
  apply replay_sound bad (fun q hq => List.all_eq_true.mp (coks q hq).1)
    ((List.length_filter_le _ _).trans_eq List.length_range) sub' len cl chosen _ run
  simp

theorem normalized {db : Array Pattern} {n d : Nat} {pool : Array Nat} {r : Record}
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (checked : check db (n+1) d pool r = true) (old : ∀ a ∈ r.anchor.base, a < 2^n)
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    {T : Family (Fin n)} (card : T.card = d) (uniform : ∀ t ∈ T, t.card = 3) :
    ¬ HasDeficientExtension (restore (maskFamily n r.anchor.base) T) := by
  obtain ⟨s, hs, len, h⟩ := choose_indices pool full uniform
  exact sound positive checked (fun _ ha => old_in_restore old T ha) hs (len.trans card) h

end ThreeProblems.FCSearch.Hyper


