import DeckFour.FiveVisit
import DeckFour.Coverage

namespace FiveCover

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DeckFour

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def Covers (n count : ℕ) (get : ℕ → ℕ) : Prop :=
  ∀ r : Fin n → Fin n → Prop, (∀ i, ¬r i i) →
    (∀ i j k, r i j → r j k → r i k) →
    ∃ t : Fin count, Nonempty (r ≃r triRel n (get t.val))

private def convertSeven (i : ℕ) (z : ℕ) : Bool :=
  upto 7 fun x => upto 7 fun y =>
    edge (code z) x y == (row (FiveRows.get7 i) y).testBit x

private def sevenRows : ℕ → List ℕ → Bool
  | _, [] => true
  | i, z::zs => convertSeven i z && sevenRows (i+1) zs

private theorem sevenRows_good : sevenRows 0 table7.flatten = true := by decide +kernel
private theorem seven_size : table7.flatten.length = 2045 := by decide +kernel

private theorem sevenRows_mem {s : List ℕ} {i z : ℕ} (h : sevenRows i s = true)
    (hz : z ∈ s) : ∃ j, j < i+s.length ∧ convertSeven j z = true := by
  induction s generalizing i with
  | nil => simp at hz
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hz with rfl | h'
    · exact ⟨i,by simp,ha⟩
    · obtain ⟨j,hj,hc⟩ := ih hs h'
      exact ⟨j,by simp only [List.length_cons]; omega,hc⟩

theorem base7 : Covers 7 2045 FiveRows.get7 := by
  intro r hi ht
  let c : CausalSet (Fin 7) := ⟨r,hi,@fun i j k => ht i j k,fun _ _ => Set.toFinite _⟩
  obtain ⟨q,hu,htr,⟨f⟩⟩ := exists_upperTriangular_iso (Fintype.card_fin 7) c
  obtain ⟨z,hz,⟨g⟩⟩ := cover7 q hu htr
  obtain ⟨j,hj,hc⟩ := sevenRows_mem sevenRows_good hz
  rw [seven_size,zero_add] at hj
  refine ⟨⟨j,hj⟩,⟨(f.trans g).trans ⟨Equiv.refl _, @fun a b => ?_⟩⟩⟩
  exact Iff.of_eq (congrArg (· = true) (eq_of_beq (upto_sound (upto_sound hc a) b)).symm)

private theorem mask_exists (n : ℕ) (f : Fin n → Bool) :
    ∃ x < 2^n, ∀ i : Fin n, x.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,H⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.bit (f 0) x, Nat.bit_lt_two_pow_succ_iff.mpr hx, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (H j)

private def liftPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

private theorem bitRow (a i j : ℕ) :
    (row a j).testBit i = (decide (i<j) && a.testBit (offset j+i)) := by
  simp [row,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem tri_upper {n a : ℕ} {i j : Fin n} (h : triRel n a i j) : i<j := by
  unfold triRel at h
  rw [bitRow, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

private theorem offset_lt {n : ℕ} (hn : n=7 ∨ n=8) {i j : ℕ} (h : i<j) (hj : j<n) :
    offset j+i<offset n := by
  rcases hn with rfl | rfl
  · exact (by decide : ∀ a b : Fin 7, a<b → offset b.val+a.val<offset 7) ⟨i,by omega⟩ ⟨j,hj⟩ h
  · exact (by decide : ∀ a b : Fin 8, a<b → offset b.val+a.val<offset 8) ⟨i,by omega⟩ ⟨j,hj⟩ h

private theorem append_old {n : ℕ} (hn : n=7 ∨ n=8) (a x : ℕ) (j : Fin n) :
    row (append n a x) j.val = row a j.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<j.val
  · have hsmall := offset_lt hn h j.isLt
    simp [bitRow,append,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
      hsmall,not_le_of_gt hsmall]
  · simp [bitRow,h]

private theorem append_last {n : ℕ} (a x : ℕ) (hx : x<2^n) :
    row (append n a x) n = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · simp [bitRow,append,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hi]
  · have he := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega) : 2^n≤2^i))
    simp [bitRow,hi,he]

private theorem pop_card_succ {n x : ℕ} (hn : n=7 ∨ n=8) (hx : x<2^n) :
    pop x = (Finset.univ.filter fun i : Fin (n+1) => x.testBit i.val = true).card := by
  rcases hn with rfl | rfl
  · exact (by decide +kernel : ∀ i : Fin 128, pop i.val =
      (Finset.univ.filter fun j : Fin 8 => i.val.testBit j.val = true).card) ⟨x,hx⟩
  · exact (by decide +kernel : ∀ i : Fin 256, pop i.val =
      (Finset.univ.filter fun j : Fin 9 => i.val.testBit j.val = true).card) ⟨x,hx⟩

theorem extend {n count total : ℕ} {get target perm cert : ℕ → ℕ} (hn : n=7 ∨ n=8)
    (hs : Covers n count get)
    (hc : ∀ i : Fin count, checked n (get i.val) total target perm (cert i.val) = true) :
    Covers (n+1) total target := by
  classical
  intro r hi ht
  have hne : (Finset.univ : Finset (Fin (n+1))).Nonempty := Finset.univ_nonempty
  obtain ⟨v,_,hmax⟩ := Finset.exists_max_image Finset.univ (inDeg r) hne
  have hdegree (j : Fin (n+1)) : inDeg r j ≤ inDeg r v := hmax j (Finset.mem_univ _)
  have hnout (j : Fin (n+1)) : ¬r v j := by
    intro hvj
    have sub : (Finset.univ.filter fun x => r x v) ⊆ (Finset.univ.filter fun x => r x j) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht _ _ _ (Finset.mem_filter.mp hz).2 hvj⟩
    have strict : (Finset.univ.filter fun x => r x v) ⊂ (Finset.univ.filter fun x => r x j) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => ?_⟩
      have hv : v ∈ Finset.univ.filter fun x => r x j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvj⟩
      rw [← he] at hv
      exact hi v (Finset.mem_filter.mp hv).2
    exact (not_lt_of_ge (hdegree j)) (Finset.card_lt_card strict)
  let s := Equiv.swap v (Fin.last n)
  let R (i j : Fin (n+1)) := r (s i) (s j)
  let q (i j : Fin n) := R i.castSucc j.castSucc
  have eqlast : s (Fin.last n) = v := Equiv.swap_apply_right _ _
  obtain ⟨idx,⟨e⟩⟩ := hs q (fun i => hi _) (fun _ _ _ h h' => ht _ _ _ h h')
  let a := get idx.val
  let pred (i : Fin n) := R (e.symm i).castSucc (Fin.last n)
  obtain ⟨x,hx,hf⟩ := mask_exists n (fun i => decide (pred i))
  have hf' (i : Fin n) : x.testBit i.val = true ↔ pred i := by rw [hf,decide_eq_true_eq]
  have hid (i j : Fin n) (hij : triRel n a i j) (hj : x.testBit j.val = true) :
      x.testBit i.val = true := (hf' i).mpr (ht _ _ _ (e.symm.map_rel_iff.mpr hij) ((hf' j).mp hj))
  let swapIso : r ≃r R := ⟨s.symm,@fun i j => by simp [R]⟩
  let relNew := triRel (n+1) (append n a x)
  let newIso : R ≃r relNew := by
    refine ⟨liftPerm e.toEquiv,@fun i j => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      have hrl : ¬R (Fin.last n) j := by simpa [R,eqlast] using hnout (s j)
      have hnr (z : Fin (n+1)) : ¬relNew (Fin.last n) z := fun h =>
        (not_lt_of_ge (Fin.le_last z)) (tri_upper h)
      simp [liftPerm,hrl,hnr]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have he := hf' (e i)
        simp only [pred, RelIso.symm_apply_apply] at he
        simpa [liftPerm,relNew,triRel,append_last a x hx] using he
      | cast j =>
        simpa [liftPerm,relNew,triRel,append_old hn] using e.map_rel_iff (a := i) (b := j)
  let f := swapIso.trans newIso
  have htop : f v = Fin.last n := by
    change (liftPerm e.toEquiv) (s.symm v) = Fin.last n
    have hh : s.symm v = Fin.last n := s.symm_apply_eq.mpr eqlast.symm
    rw [hh]
    simp [liftPerm]
  have hd (j : Fin n) : pop (row a j.val) ≤ pop x := by
    have h := hdegree (f.symm j.castSucc)
    rw [inDeg_congr f (f.symm j.castSucc), inDeg_congr f v, RelIso.apply_symm_apply, htop] at h
    have hsmall : row a j.val < 2^n :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) j.isLt.le)
    rw [pop_card_succ hn hsmall,pop_card_succ hn hx]
    simpa only [inDeg,relNew,triRel,Fin.val_castSucc,Fin.val_last,append_old hn,append_last a x hx] using h
  obtain ⟨j,⟨g⟩⟩ := checked_sound hn hx hd hid (hc idx)
  exact ⟨j,⟨f.trans g⟩⟩

end FiveCover
