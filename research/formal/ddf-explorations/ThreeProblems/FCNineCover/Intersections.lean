import FCNineCover.Invariant

/-! # Block intersection counts as an isomorphism invariant -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

private theorem absent_head {n a : Nat} {as : List Nat} (h : Good n (a::as)) :
    maskSet n a ∉ unpack n as := by
  intro hx
  obtain ⟨b,hb,eqv⟩ := mem_maskFamily.mp hx
  have he := (maskSet_bijective n).injective (a₁ := ⟨b,h.2 b (List.mem_cons_of_mem _ hb)⟩)
    (a₂ := ⟨a,h.2 _ (by simp)⟩) eqv
  have ee : b = a := congrArg Fin.val he
  exact (List.nodup_cons.mp h.1).1 (ee ▸ hb)

theorem sum_masks {n : ℕ} (A : List ℕ) (h : Good n A) (f : Finset (Fin n) → ℕ) :
    (A.map fun a => f (maskSet n a)).sum = ∑ b ∈ unpack n A, f b := by
  induction A with
  | nil => simp
  | cons a as ih =>
    have ht : Good n as := ⟨(List.nodup_cons.mp h.1).2, fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩
    simp only [List.map_cons, List.sum_cons, unpack_cons, Finset.sum_insert (absent_head h), ih ht]

theorem mask_inter (n a b : Nat) : maskSet n (a &&& b) = maskSet n a ∩ maskSet n b := by
  ext i
  simp

def intersectionValue {n : ℕ} (F : Family (Fin n)) : ℕ :=
  ∑ b ∈ F, (∑ a ∈ F, 32^(a∩b).card)^2

theorem intersection_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (F : Family (Fin n)) :
    intersectionValue (rename e F) = intersectionValue F := by
  have h (a b : Finset (Fin n)) :
      ((a.map e.toEmbedding) ∩ (b.map e.toEmbedding)).card = (a ∩ b).card := by
    rw [← Finset.map_inter, Finset.card_map]
  simp [intersectionValue, rename, h]

def intersectionCode (weight : ℕ → ℕ) (A : List ℕ) : ℕ :=
  (A.map fun b => ((A.map fun a => weight (a &&& b)).sum)^2).sum

def intersectionInvariant (n : ℕ) (weight : ℕ → ℕ)
    (hw : ∀ a b : ℕ, a < 2^n → b < 2^n → weight (a &&& b) = 32^(maskSet n (a &&& b)).card) :
    Invariant n where
  value := intersectionCode weight
  agrees := by
    have exactValue {A : List ℕ} (ha : Good n A) :
        intersectionCode weight A = intersectionValue (unpack n A) := by
      unfold intersectionCode intersectionValue
      rw [← sum_masks A ha]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      rw [← sum_masks A ha]
      congr 2
      apply List.map_congr_left
      intro a hx
      rw [hw a b (ha.2 a hx) (ha.2 b hb), mask_inter]
    intro A B ha hb e
    obtain ⟨p,h⟩ := e
    rw [exactValue ha, exactValue hb, ← h, intersection_rename]

end ThreeProblems.FCNineCover
