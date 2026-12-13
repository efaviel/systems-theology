import DeckLocal.SeparationBound
import DeckLocal.CoreBoundDiscrepancy

/-! Multivariate moments up to the number of named copies reconstruct
the joint degrees of an induced obstruction core, including the relative
placement of repeated degree colors. -/

namespace DeckLocal.Separation

open Finset DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private theorem radix_inj {t : ℕ} (B : ℕ) (pos : 0<B) (v w : Fin t → ℕ)
    (smallv : ∀ i,v i<B) (smallw : ∀ i,w i<B)
    (eqn : (∑ i, B^i.val*v i)=∑ i,B^i.val*w i) : v=w := by
  induction t with
  | zero => exact Subsingleton.elim _ _
  | succ t ih =>
    have parse (z : Fin (t+1) → ℕ) :
        (∑ i,B^i.val*z i) = z 0+B*(∑ i : Fin t,B^i.val*z i.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,mul_sum]
    rw [parse,parse] at eqn
    have first := congrArg (·%B) eqn
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (smallv 0),Nat.mod_eq_of_lt (smallw 0)] at first
    rw [first] at eqn
    have rest := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => smallv i.succ)
      (fun i => smallw i.succ) (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eqn))
    funext i
    exact Fin.cases first (fun j => congrFun rest j) i

private theorem transfer_few {A B I : Type} [Fintype I] (X : Finset A) (Y : Finset B)
    (u : A → I → ℕ) (v : B → I → ℕ) (m : ℕ) (bound : X.card ≤ m)
    (start : A) (mem : start∈X) (base : ℕ) (pos : 0<base)
    (su : ∀ a∈X, ∀ i,u a i<base) (sv : ∀ b∈Y, ∀ i,v b i<base)
    (same : ∀ j ≤ m,∀ p : Fin j → I, (∑ a∈X,∏ l,u a (p l))=∑ b∈Y,∏ l,v b (p l)) :
    ∃ b∈Y,v b = u start := by
  classical
  let e := Fintype.equivFin I
  let w (i : I) := base^(e i).val
  let enc (z : I → ℕ) := ∑ i,w i*z i
  have power (T : Finset A) (z : A → I → ℕ) (j : ℕ) :
      (∑ a∈T,(enc (z a))^j) =
        ∑ p : Fin j → I,(∏ l,w (p l))*(∑ a∈T,∏ l,z a (p l)) := by
    simp only [enc,Fintype.sum_pow,Finset.prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl (fun p _ => (mul_sum ..).symm)
  have powerY (j : ℕ) : (∑ b∈Y,(enc (v b))^j)=
        ∑ p : Fin j → I,(∏ l,w (p l))*(∑ b∈Y,∏ l,v b (p l)) := by
    simp only [enc,Fintype.sum_pow,Finset.prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl (fun p _ => (mul_sum ..).symm)
  have moments (j : ℕ) (hj : j ≤ m) : (∑ a : X,(enc (u a.1))^j) =
      ∑ b : Y,(enc (v b.1))^j := by
    rw [univ_eq_attach X,univ_eq_attach Y,Finset.sum_attach X (fun a => (enc (u a))^j),
      Finset.sum_attach Y (fun b => (enc (v b))^j),power X u j,powerY j]
    simp only [same j hj]
  have sizes := moments 0 (Nat.zero_le _)
  simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at sizes
  have vals := CoreBound.multiset_eq_of_powers (fun a : X => enc (u a.1)) (fun b : Y => enc (v b.1))
    sizes (fun j hj => moments j (hj.trans (by simpa using bound)))
  have incl : enc (u start) ∈ (univ : Finset X).val.map (fun a => enc (u a.1)) :=
    Multiset.mem_map.mpr ⟨⟨start,mem⟩,mem_univ _,rfl⟩
  rw [vals] at incl
  obtain ⟨b,_,eq⟩ := Multiset.mem_map.mp incl
  have changeIndices (z : I → ℕ) : enc z=∑ i : Fin (Fintype.card I),base^i.val*z (e.symm i) :=
    Fintype.sum_equiv e _ _ (fun i => by simp [w])
  rw [changeIndices,changeIndices] at eq
  have digits := radix_inj base pos (fun i => v b.1 (e.symm i)) (fun i => u start (e.symm i))
    (fun i => sv b.1 b.2 _) (fun i => su start mem _) eq
  exact ⟨b.1,b.2,funext fun i => by simpa using congrFun digits (e i)⟩

noncomputable def coreLabelings {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ := by
  classical
  let H (i j : ↥(crossCore r)) := decide (r i.1 j.1)
  exact (copies H r).card

/-- A core with t events and g labelled occurrences is reconstructed
at deck size t+g. Every such occurrence has precisely the core as its image. -/
theorem orbit_core_reconstruct {n k : ℕ}
    (P : CausalSet (Fin n)) [DecidableRel P.before] (s : Fin n → Fin n → Prop) [DecidableRel s]
    (profile : degreeProfile P.before=degreeProfile s) (deck : SameDeck P.before s k) (hkn : k≤n)
    (bound : (crossCore P.before).card+coreLabelings P.before≤k) : Nonempty (P.before ≃r s) := by
  classical
  let I := ↥(crossCore P.before)
  let H (i j : I) := decide (P.before i.1 j.1)
  let X := copies H P.before
  let Y := copies H s
  let U (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) (i : I) :=
    (degreeCode q (a i)).toNat
  have natural (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) (i : I) :
      (U q a i : ℤ)=degreeCode q (a i) := Int.toNat_of_nonneg (by unfold degreeCode; positivity)
  let base := (n+1)^2+1
  have small (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) (i : I) : U q a i<base := by
    have o : outDeg q (a i)≤n := by simpa [outDeg] using card_le_univ (univ.filter (q (a i)))
    have p : inDeg q (a i)≤n := by simpa [inDeg] using card_le_univ (univ.filter (fun x => q x (a i)))
    have le := Nat.mul_le_mul_right (n+1) o
    change (degreeCode q (a i)).toNat < (n+1)^2+1
    rw [← Int.ofNat_lt]
    push_cast
    rw [Int.toNat_of_nonneg (by unfold degreeCode; positivity)]
    unfold degreeCode
    nlinarith only [(by exact_mod_cast p : (inDeg q (a i) : ℤ) ≤ n), (by exact_mod_cast le : (outDeg q (a i) : ℤ)*(n+1)≤n*((n:ℤ)+1))]
  let t := (crossCore P.before).card
  have hX : t+X.card≤k := bound
  have size : Fintype.card I=t := Fintype.card_coe _
  let a₀ : I → Fin n := Subtype.val
  have start : a₀∈X := mem_copies.mpr ⟨Subtype.val_injective,fun _ _ => rfl⟩
  obtain ⟨g,hg,eqn⟩ := transfer_few X Y (U P.before) (U s) (k-t) (by omega) a₀ start base
    (Nat.succ_pos _) (fun a _ => small P.before a) (fun b _ => small s b) (fun j hj pick => by
      have z := rooted_factors deck hkn H pick (fun _ => 0) (by simpa using (show Fintype.card I+j≤k by omega))
      simp only [sub_zero,← natural] at z
      exact_mod_cast z)
  have cp := mem_copies.mp hg
  refine iso_of_colored_core P s profile ⟨g,cp.1⟩ (fun i => degreeCode_inj ?_) (fun i j =>
    decide_eq_decide.mp (cp.2 i j))
  exact (natural s g i).symm.trans ((congrArg ((↑) : ℕ → ℤ) (congrFun eqn i)).trans (natural P.before a₀ i))

#print axioms orbit_core_reconstruct

end DeckLocal.Separation

