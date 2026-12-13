import DeckFork.SeventeenAnchorPrimeModels

/-! Prime-order automorphisms of a possible fourteen-point chiral seed
with reversal-invariant nine-deck act inside the true twin classes whenever
the prime is at least five. Cauchy's theorem then restricts the group of a
twin-free seed to the primes two and three. -/

namespace DeckFork.SeventeenAnchor.PrimeSymmetry
open Finset Equiv DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

theorem small_prime {p : ℕ} (h : p.Prime) (small : p≤7) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 :=
  (show ∀a : Fin 8,a.val.Prime → a.val=2 ∨ a.val=3 ∨ a.val=5 ∨ a.val=7 by decide +kernel) ⟨p,by omega⟩ h

private theorem action {q : V→V→Prop} {s : Equiv.Perm V} (pres : s∈aut q) (single : s.IsCycle)
    (a : V) (ha : a∈s.support) (b : V) (hb : b∈s.support) :
    ∃ e : q ≃r q,e a=b ∧ ∀z,z∉s.support → e z=z := by
  obtain ⟨k,hk⟩ := single.exists_pow_eq (Equiv.Perm.mem_support.1 ha) (Equiv.Perm.mem_support.1 hb)
  have gen : s^k∈aut q := (aut q).pow_mem pres k
  refine ⟨⟨s^k,fun {_ _} => gen _ _⟩,hk,fun z hz => ?_⟩
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (Equiv.Perm.notMem_support.1 hz) k

private theorem one_cycle {q : V→V→Prop} (irr : ∀x,¬q x x) (tr : ∀{x y z},q x y → q y z → q x z)
    {s : Equiv.Perm V} (pres : s∈aut q) (single : s.IsCycle) : ∀x,classOf q (s x)=classOf q x := by
  let O := s.support
  intro x
  by_cases hx : x∈O
  · have moved : s x∈O := Equiv.Perm.mem_support.2 (fun h => Equiv.Perm.mem_support.1 hx (s.injective h))
    exact OneHeavy.transitive_orbit_rows irr tr O (action pres single) moved hx
  · rw [Equiv.Perm.notMem_support.1 hx]

/-- The conclusion includes sources with true twins. -/
theorem prime_structure {q : V→V→Prop} [DecidableRel q] (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (deck : SameDeck q (fun x y => q y x) 9)
    (chiral : ¬Nonempty (q ≃r (fun x y => q y x))) {s : Equiv.Perm V} (pres : s∈aut q)
    {p : ℕ} (prime : p.Prime) (big : 5≤p) (ord : orderOf s=p) : p=5 ∧ ∀x,classOf q (s x)=classOf q x := by
  classical
  have pr : (orderOf s).Prime := by rwa [ord]
  obtain ⟨c,h⟩ := Equiv.Perm.cycleType_prime_order pr
  rw [ord] at h
  have tally := s.sum_cycleType_le
  rw [h,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] at tally
  by_cases one : c=0
  · have cyc : s.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by rw [h,Multiset.card_replicate,one])
    refine ⟨?_,one_cycle irr tr pres cyc⟩
    by_contra ne
    have lower : 7≤p := by
      by_contra! low
      have opt := small_prime prime (by omega : p≤7)
      omega
    have size := cyc.orderOf
    apply chiral
    exact OneHeavy.orbit_seven_outside deck (by decide) irr tr s.support (by omega) (action pres cyc)
  have cap : c+1≤2 := by
    by_contra! large
    have productBound : 3*5≤(c+1)*p := Nat.mul_le_mul large big
    omega
  have two : c+1=2 := by omega
  rw [two] at h tally
  have small : p≤7 := by omega
  have options := small_prime prime small
  rcases (show p=5 ∨ p=7 by omega) with rfl|rfl
  · obtain ⟨l,keeps⟩ := conjugacy pres (Equiv.Perm.isConj_of_cycleType_eq (five_type.trans h.symm))
    exact False.elim (chiral (FiveCycle.conjugate_reverses irr tr l keeps deck))
  · obtain ⟨l,keeps⟩ := conjugacy pres (Equiv.Perm.isConj_of_cycleType_eq (seven_type.trans h.symm))
    exact False.elim (chiral (seven_reverses irr tr l keeps))

theorem prime_fixes_classes {q : V→V→Prop} [DecidableRel q] (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (deck : SameDeck q (fun x y => q y x) 9)
    (chiral : ¬Nonempty (q ≃r (fun x y => q y x))) {s : Equiv.Perm V} (pres : s∈aut q)
    {p : ℕ} (prime : p.Prime) (big : 5≤p) (ord : orderOf s=p) : ∀x,classOf q (s x)=classOf q x :=
  (prime_structure irr tr deck chiral pres prime big ord).2

theorem full_group {q : V→V→Prop} [DecidableRel q] (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (deck : SameDeck q (fun x y => q y x) 9)
    (chiral : ¬Nonempty (q ≃r (fun x y => q y x))) {p : ℕ} (prime : p.Prime)
    (dvd : p ∣ Nat.card (aut q)) : p=2 ∨ p=3 ∨ p=5 := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  rw [Nat.card_eq_fintype_card] at dvd
  obtain ⟨s,ord⟩ := exists_prime_orderOf_dvd_card (G:=aut q) p dvd
  have ord' : orderOf s.val=p := (orderOf_injective (aut q).subtype Subtype.coe_injective s).trans ord
  by_cases big : 5≤p
  · exact Or.inr (Or.inr (prime_structure irr tr deck chiral s.property prime big ord').1)
  have options := small_prime prime (by omega : p≤7)
  omega

/-- Cauchy's theorem converts the element result into a restriction on
the cardinality of the full automorphism group of a twin-free order. -/
theorem twin_free_group {q : V→V→Prop} [DecidableRel q] (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (deck : SameDeck q (fun x y => q y x) 9)
    (chiral : ¬Nonempty (q ≃r (fun x y => q y x))) (free : TwinFree q)
    {p : ℕ} (prime : p.Prime) (dvd : p ∣ Nat.card (aut q)) : p=2 ∨ p=3 := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  rw [Nat.card_eq_fintype_card] at dvd
  obtain ⟨s,ord⟩ := exists_prime_orderOf_dvd_card (G:=aut q) p dvd
  have ord' : orderOf s.val=p := (orderOf_injective (aut q).subtype Subtype.coe_injective s).trans ord
  by_contra! no
  have big : 5≤p := by
    by_contra! low
    have options := small_prime prime (by omega : p≤7)
    omega
  have fixes := prime_fixes_classes irr tr deck chiral s.property prime big ord'
  have same : s.val=1 := by
    apply Equiv.ext
    intro x
    exact free (congrArg Subtype.val (fixes x))
  rw [same,orderOf_one] at ord'
  omega

#print axioms prime_structure
#print axioms full_group
#print axioms prime_fixes_classes
#print axioms twin_free_group
end
end DeckFork.SeventeenAnchor.PrimeSymmetry

