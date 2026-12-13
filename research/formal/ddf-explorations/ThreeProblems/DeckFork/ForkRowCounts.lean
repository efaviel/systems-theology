import DeckFork.ForkRowMoment

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {P : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before]

theorem equal_private_counts (F : MiddleFork P) (same : inDeg P.before F.left = inDeg P.before F.right) :
    privateCount F false = privateCount F true := by
  let r := trimRel P
  let l := F.trimOrder false 1
  let u := F.trimOrder false 2
  have opp1 : F.trimOrder true 1 = u := (skip P).injective (by change skip P _ = skip P (F.trimOrder false 2); rw [F.skip_trimOrder,F.skip_trimOrder]; rfl)
  have opp2 : F.trimOrder true 2 = l := (skip P).injective (by change skip P _ = skip P (F.trimOrder false 1); rw [F.skip_trimOrder,F.skip_trimOrder]; rfl)
  have h (a c : Fin m) := card_filter_add_card_filter_not (s:=univ.filter (fun x => r x a)) (p:=fun x => r x c)
  have a := h l u
  have b := h u l
  simp only [Finset.filter_filter] at a b
  have common : (univ.filter fun x => r x l ∧ r x u) = univ.filter fun x => r x u ∧ r x l := by ext; simp [and_comm]
  rw [← common] at b
  have dl := trim_in (P:=P) (F.trimOrder false 1)
  have dr := trim_in (P:=P) (F.trimOrder false 2)
  rw [F.skip_trimOrder] at dl dr
  change inDeg r l + 1 = inDeg P.before F.left at dl
  change inDeg r u + 1 = inDeg P.before F.right at dr
  change _ + _ = inDeg r l at a
  change _ + _ = inDeg r u at b
  have one : univ.filter (BelowFirst (trimRel P) (F.trimOrder false)) = univ.filter (fun x => r x l ∧ ¬r x u) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,BelowFirst]
    rfl
  have two : univ.filter (BelowFirst (trimRel P) (F.trimOrder true)) = univ.filter (fun x => r x u ∧ ¬r x l) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,BelowFirst,opp1,opp2]
    rfl
  rw [privateCount,privateCount,one,two]
  omega

theorem branch_pasts_of_empty (F : MiddleFork P) (zero : ∀ b, privateCount F b = 0) :
    ∀ x, P.before x F.left ↔ P.before x F.right := by
  intro x
  have cut (b : Bool) : ¬BelowFirst P.before (F.order b) x := by
    intro h
    have off : x ≠ P.bot := by
      intro e
      have mid := (F.middleAt b 2).2
      have nb : F.order b 2 ≠ P.bot := fun eb => by have := (in_zero_iff (P:=P) _).2 eb; omega
      exact h.2 (e ▸ P.bot_before _ nb)
    obtain ⟨i,eq⟩ := skip_onto P off
    have hi : BelowFirst (trimRel P) (F.trimOrder b) i := by
      simpa only [BelowFirst,trimRel,F.skip_trimOrder,eq] using h
    have pos : 0 < privateCount F b := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [zero] at pos
    omega
  exact ⟨fun l => of_not_not (fun r => cut false ⟨l,r⟩),fun r => of_not_not (fun l => cut true ⟨r,l⟩)⟩

#print axioms equal_private_counts
end
end DeckFork
