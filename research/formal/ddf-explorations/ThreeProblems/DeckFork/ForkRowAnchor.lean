import DeckFork.ForkGuardPlacement

/-! A unique exclusive predecessor on each branch identifies two four-point
anchors. Their complete unary profiles can be aligned on a nine-card deck. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def BelowFirst (r : Fin n → Fin n → Prop) (z : ForkRoot → Fin n) (x : Fin n) : Prop :=
  r x (z 1) ∧ ¬r x (z 2)

instance (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) (x : Fin n) :
    Decidable (BelowFirst r z x) := inferInstanceAs (Decidable (_ ∧ ¬_))

def HasSingleRows (F : MiddleFork P) : Prop :=
  ∀ b, ∃! x, BelowFirst (trimRel P) (F.trimOrder b) x

def lowerTest : Probe (ForkRoot ⊕ Fin 1) := fun _ A =>
  if A (Sum.inr 0) (Sum.inl 1) && !A (Sum.inr 0) (Sum.inl 2) then 1 else 0

theorem lowerTest_value (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) :
    rooted r lowerTest z = ((univ.filter (BelowFirst r z)).card : ℤ) := by
  let _ : DecidableEq (Fin 1) := fun a b => Classical.propDecidable (a=b)
  unfold rooted
  calc
    _ = ∑ x, if BelowFirst r z x then (1:ℤ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _
      intro f
      by_cases le : r (f 0) (z 1) <;> by_cases re : r (f 0) (z 2) <;>
        simp [evalProbe,lowerTest,BelowFirst,le,re]
    _ = _ := by rw [← sum_filter]; simp

private theorem lowerTest_one (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) :
    rooted r lowerTest z = 1 ↔ ∃! x,BelowFirst r z x := by
  have cast (a : ℕ) : (a:ℤ) = 1 ↔ a = 1 := by omega
  rw [lowerTest_value,cast,Finset.card_eq_one]
  constructor
  · rintro ⟨a,eq⟩
    have mem (x : Fin n) : BelowFirst r z x ↔ x=a := by
      simpa only [mem_filter,mem_univ,true_and,mem_singleton] using Finset.ext_iff.mp eq x
    exact ⟨a,(mem a).2 rfl,fun y hy => (mem y).1 hy⟩
  · rintro ⟨a,p,unique⟩
    refine ⟨a,?_⟩
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨unique x,fun e => e ▸ p⟩

theorem singleRows_transfer (F : MiddleFork P) (G : MiddleFork Q) (source : HasSingleRows F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) : HasSingleRows G := by
  let A := fun _ : Unit => lowerTest
  have trimmed := trim_deck P Q deck (by omega)
  have eq := align_marked_profiles (arity:=fun _ : Unit => 1) trimmed hkm trimMarker F.trim_marker G.trim_marker
    F.trim_weight_pos.ne' A (fun _ _ => by simp [ForkRoot,TrimWitness]; omega)
  have atP (b : Bool) : rooted (trimRel P) lowerTest (F.trimOrder b) = 1 := (lowerTest_one _ _).2 (source b)
  intro b
  apply (lowerTest_one _ _).1
  rcases eq with ⟨a,c⟩ | ⟨a,c⟩
  · cases b
    · exact (congrFun a ()).symm.trans (atP false)
    · exact (congrFun c ()).symm.trans (atP true)
  · cases b
    · exact (congrFun c ()).symm.trans (atP true)
    · exact (congrFun a ()).symm.trans (atP false)

abbrev RowRoot := ForkRoot ⊕ Unit

def rowPoint (F : MiddleFork P) (S : HasSingleRows F) (b : Bool) : Fin m :=
  Classical.choose (S b)

theorem rowPoint_spec (F : MiddleFork P) (S : HasSingleRows F) (b : Bool) (x : Fin m) :
    BelowFirst (trimRel P) (F.trimOrder b) x ↔ x = rowPoint F S b := by
  obtain ⟨atRow,unique⟩ := Classical.choose_spec (S b)
  exact ⟨unique _,fun h => h ▸ atRow⟩

def rowOrder (F : MiddleFork P) (S : HasSingleRows F) (b : Bool) : RowRoot → Fin m :=
  Sum.elim (F.trimOrder b) (fun _ => rowPoint F S b)

private def selectRow : Probe RowRoot := fun _ A =>
  if A (Sum.inr ()) (Sum.inl 1) && !A (Sum.inr ()) (Sum.inl 2) then 1 else 0

def rowMark : Probe (RowRoot ⊕ TrimWitness) := gate selectRow (focus Sum.inl trimMarker)

theorem row_marker (F : MiddleFork P) (S : HasSingleRows F) : TwoMarks (rooted (trimRel P) rowMark)
    (rowOrder F S false) (rowOrder F S true) (trimWeight F) := by
  intro z
  have sel : evalProbe (trimRel P) selectRow z =
      if BelowFirst (trimRel P) (z ∘ Sum.inl) (z (Sum.inr ())) then 1 else 0 := by
    by_cases le : trimRel P (z (.inr ())) (z (.inl 1)) <;> by_cases re : trimRel P (z (.inr ())) (z (.inl 2)) <;>
      simp [evalProbe,selectRow,BelowFirst,le,re]
  have recognize (b : Bool) : z = rowOrder F S b ↔ z ∘ Sum.inl = F.trimOrder b ∧
      BelowFirst (trimRel P) (z ∘ Sum.inl) (z (Sum.inr ())) := by
    constructor
    · rintro rfl
      exact ⟨rfl,(rowPoint_spec F S b _).2 rfl⟩
    · rintro ⟨core,leaf⟩
      rw [core,rowPoint_spec] at leaf
      funext i
      cases i with
      | inl i => exact congrFun core i
      | inr i => exact leaf
  rw [rowMark,rooted_gate,rooted_focus,F.trim_marker,sel]
  by_cases good : BelowFirst (trimRel P) (z ∘ Sum.inl) (z (Sum.inr ()))
  · simp only [ite_eq_left good,one_mul,recognize,and_iff_left good]
  · simp only [zero_mul,recognize,good,and_false,ite_false,add_zero]

/-- All one-event tests against the four-point anchor share one orientation. -/
theorem align_row_features (F : MiddleFork P) (G : MiddleFork Q) (S : HasSingleRows F) (R : HasSingleRows G)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) :
    ∃ b : Bool, ∀ d (W : Probe (RowRoot ⊕ Fin 1)),
      rooted (trimRel P) W (rowOrder F S d) = rooted (trimRel Q) W (rowOrder G R (if d then !b else b)) := by
  let A := fun W : Probe (RowRoot ⊕ Fin 1) => W
  have h := align_marked_profiles (arity:=fun _ : Probe (RowRoot ⊕ Fin 1) => 1)
    (trim_deck P Q deck (by omega)) hkm rowMark (row_marker F S) (row_marker G R)
    F.trim_weight_pos.ne' A (fun _ _ => by simpa [RowRoot,ForkRoot,TrimWitness] using hk)
  rcases h with ⟨x,y⟩ | ⟨x,y⟩
  · refine ⟨false,?_⟩
    intro b W
    cases b
    · exact congrFun x W
    · exact congrFun y W
  · refine ⟨true,?_⟩
    intro b W
    cases b
    · exact congrFun x W
    · exact congrFun y W

#print axioms align_row_features
end
end DeckFork
