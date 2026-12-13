import FCDual.Masks
import FCDual.Embedding
import FCSearch.Augment

/-!
# Certificates for vertex augmentation

An embedding supplies an obstruction to a proposed set of new blocks. The
graph search enumerates selections of a prescribed size whose pairs have
survived all certified incompatibilities.
-/

namespace ThreeProblems.FCSearch.Clique

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual

structure Pattern where
  n : Nat
  blocks : List Nat
  deriving Inhabited

def field (p i : Nat) := (p >>> (4*i)) % 16

def valid (m n p : Nat) : Bool := (List.range m).all fun i =>
  decide (field p i < n) && (List.range i).all fun j => decide (field p j ≠ field p i)

private theorem fields {m n p : Nat} (h : valid m n p) :
    ∀ i < m, field p i < n ∧ ∀ j < i, field p j ≠ field p i := by
  simpa [valid, List.all_eq_true] using h

def embed {m n p : Nat} (h : valid m n p) : Fin m ↪ Fin n where
  toFun := fun i => ⟨field p i, (fields h i i.isLt).1⟩
  inj' := by
    intro i j he
    have eq : field p i = field p j := congrArg Fin.val he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hi | hi | hi
    · exact ((fields h j j.isLt).2 i hi eq).elim
    · exact hi
    · exact ((fields h i i.isLt).2 j hi eq.symm).elim

def push (p a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if a.testBit k then 2^(field p k) else 0) ||| push p a k

theorem push_bit (p a i n : Nat) : (push p a n).testBit i = true ↔
    ∃ j < n, a.testBit j = true ∧ field p j = i := by
  induction n with
  | zero => simp [push]
  | succ n ih =>
    rw [push, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases h : a.testBit n
    · simp only [h, ↓reduceIte, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (he | ⟨j,hj,hb,hf⟩)
        · exact ⟨n, by omega, h, he⟩
        · exact ⟨j, by omega, hb, hf⟩
      · rintro ⟨j,hj,hb,hf⟩
        obtain he | hl := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
        · exact Or.inl (he ▸ hf)
        · exact Or.inr ⟨j,hl,hb,hf⟩
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, false_or]
      constructor
      · rintro ⟨j,hj,hb,hf⟩
        exact ⟨j,by omega,hb,hf⟩
      · rintro ⟨j,hj,hb,hf⟩
        have hn : j ≠ n := by rintro rfl; simp [h] at hb
        exact ⟨j,by omega,hb,hf⟩

theorem mask_push {m n p : Nat} (h : valid m n p) (a : Nat) :
    (maskSet m a).map (embed h) = maskSet n (push p a m) := by
  ext i
  rw [Finset.mem_map, mem_maskSet, push_bit]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,j.isLt,mem_maskSet.mp hj,rfl⟩
  · rintro ⟨j,hj,hb,hf⟩
    exact ⟨⟨j,hj⟩,mem_maskSet.mpr hb,Fin.ext hf⟩

def agrees (n : Nat) (Q : Pattern) (p : Nat) (target : List Nat) : Bool :=
  valid Q.n n p && Q.blocks.all fun a => target.contains (push p a Q.n)

theorem excludes {n : Nat} {Q : Pattern} {p : Nat} {target : List Nat}
    (h : agrees n Q p target) (positive : ¬ HasDeficientExtension (maskFamily Q.n Q.blocks))
    {H : Family (Fin n)} (contains : ∀ a ∈ target, maskSet n a ∈ H) :
    ¬ HasDeficientExtension H := by
  obtain ⟨hv,hm⟩ := Bool.and_eq_true_iff.mp h
  intro fail
  apply positive (pullback_deficient (embed hv) _ fail)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp ha
  rw [mask_push hv]
  apply contains
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hm b hb)

/-- The first argument bounds recursion. Starting it at the pool length
tests every clique of the requested size. -/
def walk {α : Type} (edge : α → α → Bool) (leaf : List α → Bool) :
    Nat → Nat → List α → List α → Bool
  | _, 0, selected, _ => leaf selected
  | 0, _+1, _, _ => true
  | _+1, _+1, _, [] => true
  | f+1, k+1, selected, x::xs =>
    walk edge leaf f k (x::selected) (xs.filter (edge x)) &&
      walk edge leaf f (k+1) selected xs

theorem walk_sound {α : Type} {edge : α → α → Bool} {leaf : List α → Bool}
    {fuel k : Nat} {selected pool s : List α}
    (enough : pool.length ≤ fuel) (sub : s.Sublist pool)
    (card : s.length = k) (cl : s.Pairwise (fun a b => edge a b = true))
    (checked : walk edge leaf fuel k selected pool = true) :
    leaf (s.reverse ++ selected) = true := by
  induction fuel generalizing selected pool s k with
  | zero =>
    obtain rfl : pool = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : s = [] := List.sublist_nil.mp sub
    subst k
    simpa [walk] using checked
  | succ f ih =>
    cases s with
    | nil =>
      subst k
      simpa [walk] using checked
    | cons a s =>
      cases pool with
      | nil => simp at sub
      | cons x xs =>
        subst k
        have tailLen : xs.length ≤ f := by simpa using enough
        obtain ⟨take,skip⟩ := Bool.and_eq_true_iff.mp checked
        cases sub with
        | cons _ h => exact ih tailLen h rfl cl skip
        | cons_cons _ h =>
          obtain ⟨edges,hcl⟩ := List.pairwise_cons.mp cl
          have hs : s.filter (edge a) = s := List.filter_eq_self.mpr edges
          have sub' : s.Sublist (xs.filter (edge a)) := hs ▸ h.filter (edge a)
          have r := ih ((List.length_filter_le _ _).trans tailLen) sub' rfl hcl take
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using r

end ThreeProblems.FCSearch.Clique


