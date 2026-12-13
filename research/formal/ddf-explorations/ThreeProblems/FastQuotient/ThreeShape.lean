import FastQuotient.ThreeArithmetic
import FastQuotient.HeightTwo

namespace FastQuotient.Three
open Finset DeckLocal.RigidCore
abbrev V := Fin 9
def maskAt (m j : ℕ) := if j-2 < m then j-2 else j-1
def edge (m : ℕ) (i j : V) : Prop :=
  i.val < 3 ∧ 3 ≤ j.val ∧ (maskAt m j.val).testBit i.val = true

def listed (m : ℕ) := m = 1 ∨ m = 3 ∨ m = 7
def weight (w : ℕ) (i : V) := mass w i.val


instance (m : ℕ) : DecidableRel (edge m) := fun i j => by unfold edge; infer_instance

def place (p : List ℕ) (i : V) : V := ⟨p.getD i.val 0 % 9,Nat.mod_lt _ (by decide)⟩

private theorem permCheck {m : ℕ} (hm : listed m) :
    ∀ p ∈ moves m, p.length=9 ∧ (∀ i : V, p.getD i.val 0 < 9) ∧
      (∀ i j : V, place p i = place p j → i = j) ∧
      (∀ i j, edge m (place p i) (place p j) ↔ edge m i j) := by
  obtain rfl|rfl|rfl := hm <;> decide +kernel

private theorem checkShape {m : ℕ} (hm : listed m) :
    (∀ i j : V, i ≠ j → ∃ z, ¬(edge m i z ↔ edge m j z) ∨ ¬(edge m z i ↔ edge m z j)) ∧
    (∀ x y z : V, edge m x y → ¬edge m y z) ∧
    (∀ x : V, ∃ y, edge m x y ∨ edge m y x) := by
  obtain rfl|rfl|rfl := hm <;> decide +kernel

theorem shapeFacts {m : ℕ} (hm : listed m) : TwinFree (edge m) ∧ HeightTwo (edge m) ∧ NoIsolate (edge m) := by
  obtain ⟨diff,flat,used⟩ := checkShape hm
  refine ⟨?_,fun {_ _ _} => flat _ _ _,used⟩
  intro i j eq
  by_contra ne
  obtain ⟨z,h|h⟩ := diff i j ne
  · exact h (Iff.of_eq (congrArg Prod.fst (congrFun eq z)))
  · exact h (Iff.of_eq (congrArg Prod.snd (congrFun eq z)))

private theorem digit_small (w i : ℕ) : digit w i < 8 := by
  induction i generalizing w with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ t ih => exact ih _

private theorem moved (p : List ℕ) (len : p.length=9) (bound : ∀ i : V, p.getD i.val 0<9)
    (w : ℕ) (i : V) : weight (move p w) i = weight w (place p i) := by
  let j : Fin (p.map (digit w)).length := ⟨i.val,by simp [len]⟩
  have h := digit_pack (p.map (digit w)) (by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact digit_small _ _) j
  have pi : i.val < p.length := by simp [len]
  have read : p.getD i.val 0 = p[i.val] := by simp [List.getD,pi]
  unfold weight mass move
  congr 1
  change digit (pack (p.map (digit w))) j.val = digit w ((p.getD i.val 0) % 9)
  rw [Nat.mod_eq_of_lt (bound i),read,h]
  exact List.getElem_map ..

theorem auto_to_canonical {m : ℕ} (hm : listed m) (w : ℕ) :
    ∃ g : edge m ≃r edge m, ∀ i, weight (canonical m w) i = weight w (g i) := by
  rcases canonical_witness m w with unchanged|⟨p,hp,moveEq⟩
  · exact ⟨RelIso.refl _,fun i => congrArg (fun z => weight z i) unchanged⟩
  · obtain ⟨len,bound,inj,rel⟩ := permCheck hm p hp
    let g : edge m ≃r edge m := ⟨Equiv.ofBijective (place p) ⟨@inj,Finite.surjective_of_injective @inj⟩,fun {_ _} => rel _ _⟩
    exact ⟨g,fun i => moveEq ▸ moved p len bound w i⟩

def encode (w : V → ℕ) := pack (List.ofFn fun i => w i-1)

theorem encode_valid (w : V → ℕ) (pos : ∀ i, 0<w i) (total : (∑ i,w i)=15) :
    encode w ∈ codes 9 6 ∧ weight (encode w) = w := by
  let v := List.ofFn fun i => w i-1
  have hl : v.length=9 := by simp [v]
  have add : (∑ i, ((w i-1)+1)) = ∑ i,w i := sum_congr rfl (fun i _ => by have := pos i; omega)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,total] at add
  have sum : (∑ i,(w i-1))=6 := by omega
  have hv : v.sum=6 := by simpa only [v,List.sum_ofFn] using sum
  refine ⟨?_,?_⟩
  · change pack v ∈ codes 9 6
    simpa only [hl,hv] using pack_mem v
  · funext i
    let j : Fin v.length := ⟨i.val,by simp [hl]⟩
    have small : ∀ z ∈ v, z<8 := by
      intro z hz
      have le := List.single_le_sum (fun a _ => Nat.zero_le a) z hz
      omega
    have read := digit_pack v small j
    have d : digit (encode w) i.val = w i-1 := by
      change digit (pack v) j.val = _
      rw [read]
      simp only [v,List.get_eq_getElem,List.getElem_ofFn,j]
    exact (congrArg (· + 1) d).trans (by have := pos i; omega)

end FastQuotient.Three

