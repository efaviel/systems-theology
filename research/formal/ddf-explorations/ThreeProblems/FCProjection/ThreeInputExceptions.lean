import FCBulk.ConeRadix

/-! Counting the output masks forced by each sublist of the three inputs
certifies the corresponding homogeneous indicator inequality. -/

namespace ThreeProblems.FCProjection.ThreeInput

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual ThreeProblems.FCAnchors.UnionCone
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 2000000

structure Rule where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  v : Nat
  z : Nat
  k : Nat
  deriving Repr

def Rule.inputs (t : Rule) := [t.a,t.b,t.c]
def Rule.outputs (t : Rule) := [t.u,t.v,t.z]

def forced (A yes : List Nat) (v : Nat) : Bool :=
  let h := upper (A ++ yes) v
  yes.any (fun a => (a ||| h) == v)

private theorem forced_mem {n : Nat} {A yes : List Nat} {v : Nat} (x : Test n A)
    (hy : ∀ a ∈ yes, maskSet n a ∈ x.val) (h : forced A yes v = true) :
    maskSet n v ∈ x.val := by
  let x' : Test n (A ++ yes) := ⟨x.val,x.property.1,by
    intro a ha b hb
    obtain ⟨g,hg,rfl⟩ := mem_maskFamily.mp hb
    rcases List.mem_append.mp hg with hA | hs
    · exact x.property.2 _ ha _ (mem_maskFamily.mpr ⟨_,hA,rfl⟩)
    · exact x.property.1 _ ha _ (hy g hs)⟩
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp h
  have result := upper_adjoin x' (A ++ yes) (fun _ hb => hb) a v (hy a ha)
  rw [beq_iff_eq.mp e] at result
  exact result

def cap (n : Nat) := 2^n-1

def legal3 (n : Nat) (A : List Nat) (t : Rule) : Bool :=
  t.inputs.all (fun a => decide (a < 2^n ∧ (cap n ||| a) = cap n)) &&
    t.outputs.all (fun a => decide (a < 2^n)) &&
    t.inputs.sublists.all (fun yes => decide (yes.length ≤ t.outputs.countP (forced A yes)))

private def selected {n A} (x : Test n A) := fun a => decide (maskSet n a ∈ x.val)

private theorem bit_count {n A} (x : Test n A) (as : List Nat) :
    (as.map (bit x)).sum = (as.countP (selected x) : Int) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    by_cases h : maskSet n a ∈ x.val
    · simp [selected,bit,h,List.sum_cons,ih,add_comm]
    · simp [selected,bit,h,List.sum_cons,ih]

private theorem count_le {n A} (x : Test n A) (t : Rule)
    (h : t.inputs.sublists.all (fun yes => decide (yes.length ≤ t.outputs.countP (forced A yes))) = true) :
    t.inputs.countP (selected x) ≤ t.outputs.countP (selected x) := by
  let yes := t.inputs.filter (selected x)
  have hm : yes ∈ t.inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  calc
    _ = yes.length := List.countP_eq_length_filter
    _ ≤ _ := of_decide_eq_true (List.all_eq_true.mp h yes hm)
    _ ≤ _ := List.countP_mono_left fun a _ ha => decide_eq_true
      (forced_mem x (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2) ha)

def move (n a b k : Nat) : Term := ⟨cap n,a,b,k⟩

def Rule.moves (t : Rule) (n : Nat) : List Term :=
  [move n t.a t.u t.k, move n t.b t.v t.k, move n t.c t.z t.k]

private def value {n A} (x : Test n A) (ts : List Term) : Int :=
  ∑ i ∈ Finset.range (2^n), coefficient ts i * bit x i

private theorem empty_value {n A} (x : Test n A) : value x [] = 0 := by
  simp [value,coefficient]

private theorem cons_value {n A} (x : Test n A) (t : Term) (ts : List Term) :
    value x (t::ts) = (∑ i ∈ Finset.range (2^n), atom t i * bit x i) + value x ts := by
  simp only [value,coefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]

private theorem append_value {n A} (x : Test n A) (ts us : List Term) :
    value x (ts ++ us) = value x ts + value x us := by
  simp only [value,coefficient,List.map_append,List.sum_append,add_mul,Finset.sum_add_distrib]

private theorem move_value {n A} (x : Test n A) {a b k : Nat}
    (ha : a < 2^n ∧ (cap n ||| a) = cap n) (hb : b < 2^n) :
    (∑ i ∈ Finset.range (2^n), atom (move n a b k) i * bit x i) =
      (k : Int) * (bit x b - bit x a) := by
  have htop : cap n < 2^n := by unfold cap; have := Nat.two_pow_pos n; omega
  have hjoin : (cap n ||| a) < 2^n := by rw [ha.2]; exact htop
  rw [atom_sum x (move n a b k) htop ha.1 hjoin hb]
  change (k : Int) * (bit x (cap n ||| a) + bit x b - bit x (cap n) - bit x a) = _
  rw [ha.2]
  ring

private theorem rule_nonnegative {n A} (x : Test n A) (t : Rule) (ok : legal3 n A t = true) :
    0 ≤ value x (t.moves n) := by
  simp only [legal3,Bool.and_eq_true] at ok
  obtain ⟨⟨hi,ho⟩,hall⟩ := ok
  have hb (a) (h : a ∈ t.inputs) := of_decide_eq_true (List.all_eq_true.mp hi a h)
  have hu (a) (h : a ∈ t.outputs) := of_decide_eq_true (List.all_eq_true.mp ho a h)
  have he : value x (t.moves n) =
      (t.k : Int) * ((t.outputs.map (bit x)).sum - (t.inputs.map (bit x)).sum) := by
    simp only [Rule.moves,cons_value,empty_value,Rule.inputs,Rule.outputs,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    rw [move_value x (hb t.a (by simp [Rule.inputs])) (hu t.u (by simp [Rule.outputs])),
      move_value x (hb t.b (by simp [Rule.inputs])) (hu t.v (by simp [Rule.outputs])),
      move_value x (hb t.c (by simp [Rule.inputs])) (hu t.z (by simp [Rule.outputs]))]
    ring
  rw [he,bit_count,bit_count]
  exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast count_le x t hall))

def check (n width : Nat) (A w : List Nat) (ts : List Term) (rs : List Rule) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    ts.all (legal n A) && rs.all (legal3 n A) &&
    FCBulk.ConeRadix.balance n width w (ts ++ rs.flatMap (fun t => t.moves n))

/-- A balanced combination of nonnegative pair and triple rules forces positivity. -/
theorem forces {n width : Nat} {A w : List Nat} {ts : List Term} {rs : List Rule}
    (ok : check n width A w ts rs = true) : ¬HasDeficientExtension (maskFamily n A) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hw,ht⟩,hr⟩,hb⟩ := ok
  obtain ⟨j,hj,hpos⟩ := List.any_eq_true.mp hw
  apply forcesOfRows (w:=w) ⟨j,List.mem_range.mp hj,of_decide_eq_true hpos⟩
  intro x
  have base (us : List Term) (ok : ∀ t ∈ us, legal n A t = true) : 0 ≤ value x us := by
    induction us with
    | nil => rw [empty_value]
    | cons t us ih =>
      rw [cons_value]
      exact add_nonneg (atom_nonnegative x t (ok t (by simp)))
        (ih (fun t th => ok t (List.mem_cons_of_mem _ th)))
  have extra (us : List Rule) (ok : ∀ t ∈ us, legal3 n A t = true) :
      0 ≤ value x (us.flatMap (fun t => t.moves n)) := by
    induction us with
    | nil => rw [List.flatMap_nil,empty_value]
    | cons t us ih =>
      rw [List.flatMap_cons,append_value]
      exact add_nonneg (rule_nonnegative x t (ok t (by simp)))
        (ih (fun t th => ok t (List.mem_cons_of_mem _ th)))
  have positive := add_nonneg (base ts (List.all_eq_true.mp ht)) (extra rs (List.all_eq_true.mp hr))
  rw [← append_value] at positive
  rw [← score_eq]
  exact positive.trans_eq (Finset.sum_congr rfl fun i hi => by
    rw [FCBulk.ConeRadix.balance_sound hb i (Finset.mem_range.mp hi)])

open Lean Meta Elab Term in
elab "tripleTerms% " n:num w:num entries:num data:num : term => do
  let b := n.getNat
  let width := w.getNat
  let size := 2^b
  let mut raw := data.getNat
  let mut terms := #[]
  for _ in [:entries.getNat] do
    let fields := (List.range 6).map fun j => mkNatLit ((raw >>> (j*b)) % size)
    let k := mkNatLit ((raw >>> (6*b)) % (2^width))
    terms := terms.push (mkAppN (mkConst ``Rule.mk) (fields ++ [k]).toArray)
    raw := raw >>> (6*b+width)
  if raw != 0 then throwError "trailing triple-rule data"
  return ← mkListLit (mkConst ``Rule) terms.toList

end ThreeProblems.FCProjection.ThreeInput
