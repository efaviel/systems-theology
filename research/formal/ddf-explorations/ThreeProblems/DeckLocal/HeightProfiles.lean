import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
import Mathlib.Logic.Equiv.Basic

/-! Directed degree profiles, feasible comparisons, and comparisons forced by the profile. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}

abbrev Degree := ℕ × ℕ

def label (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) : Degree :=
  (outDeg r x,inDeg r x)

def Below (p q : Degree) : Prop := q.1<p.1 ∧ p.2<q.2

instance (p q : Degree) : Decidable (Below p q) := by unfold Below; infer_instance

/-- Degree profile equality gives a bijection of fibers, including repeated degree pairs. -/
theorem match_labels {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : degreeProfile r = degreeProfile s) :
    ∃ e : Equiv.Perm (Fin n),∀ x,label s (e x)=label r x := by
  classical
  have eq (q : Degree) : Fintype.card {x : Fin n // label r x=q} =
      Fintype.card {y : Fin n // label s y=q} := by
    have count := congrArg (Multiset.count q) h
    change ((Finset.univ : Finset (Fin n)).val.map (label r)).count q =
      ((Finset.univ : Finset (Fin n)).val.map (label s)).count q at count
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at count
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using count
  let f (q : Degree) := Fintype.equivOfCardEq (eq q)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

def future (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :=
  Finset.univ.filter fun y => r x y

def past (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :=
  Finset.univ.filter fun y => r y x

def possibleFuture (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :=
  Finset.univ.filter fun y => Below (label r x) (label r y)

def possiblePast (r : Fin n → Fin n → Prop) [DecidableRel r] (y : Fin n) :=
  Finset.univ.filter fun x => Below (label r x) (label r y)

def FullFuture (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) : Prop :=
  (possibleFuture r x).card=outDeg r x

def FullPast (r : Fin n → Fin n → Prop) [DecidableRel r] (y : Fin n) : Prop :=
  (possiblePast r y).card=inDeg r y

theorem below_of_edge {r : Fin n → Fin n → Prop} [DecidableRel r]
    (irr : ∀ x,¬r x x) (tr : ∀ {x y z},r x y → r y z → r x z) {x y} (h : r x y) :
    Below (label r x) (label r y) := by
  constructor
  · change (future r y).card < (future r x).card
    apply Finset.card_lt_card
    apply Finset.ssubset_of_subset_of_ssubset (s₂:=((future r x).erase y))
    · intro z hz
      have yz := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun e => irr y (e ▸ yz),Finset.mem_filter.mpr ⟨by simp,tr h yz⟩⟩
    · exact Finset.erase_ssubset (Finset.mem_filter.mpr ⟨by simp,h⟩)
  · change (past r x).card < (past r y).card
    apply Finset.card_lt_card
    apply Finset.ssubset_of_subset_of_ssubset (s₂:=((past r y).erase x))
    · intro z hz
      have zx := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun e => irr x (e ▸ zx),Finset.mem_filter.mpr ⟨by simp,tr zx h⟩⟩
    · exact Finset.erase_ssubset (Finset.mem_filter.mpr ⟨by simp,h⟩)

theorem fullFuture_iff {r : Fin n → Fin n → Prop} [DecidableRel r]
    (irr : ∀ x,¬r x x) (tr : ∀ {x y z},r x y → r y z → r x z) {x} :
    FullFuture r x ↔ ∀ y,Below (label r x) (label r y) → r x y := by
  have sub : future r x ⊆ possibleFuture r x := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨by simp,below_of_edge irr tr (Finset.mem_filter.mp hy).2⟩
  constructor
  · intro h y hy
    have eq := Finset.eq_of_subset_of_card_le sub h.le
    have mem : y∈possibleFuture r x := Finset.mem_filter.mpr ⟨Finset.mem_univ y,hy⟩
    rw [←eq] at mem
    exact (Finset.mem_filter.mp mem).2
  · intro h
    exact congrArg Finset.card (Finset.Subset.antisymm (fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ y,h y (Finset.mem_filter.mp hy).2⟩) sub)

theorem fullPast_iff {r : Fin n → Fin n → Prop} [DecidableRel r]
    (irr : ∀ x,¬r x x) (tr : ∀ {x y z},r x y → r y z → r x z) {y} :
    FullPast r y ↔ ∀ x,Below (label r x) (label r y) → r x y := by
  have sub : past r y ⊆ possiblePast r y := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨by simp,below_of_edge irr tr (Finset.mem_filter.mp hx).2⟩
  constructor
  · intro h x hx
    have eq := Finset.eq_of_subset_of_card_le sub h.le
    have mem : x∈possiblePast r y := Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩
    rw [←eq] at mem
    exact (Finset.mem_filter.mp mem).2
  · intro h
    exact congrArg Finset.card (Finset.Subset.antisymm (fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,h x (Finset.mem_filter.mp hx).2⟩) sub)

theorem full_congr {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (same : ∀ z,label s (e z)=label r z) (x : Fin n) :
    (FullFuture s (e x) ↔ FullFuture r x) ∧ (FullPast s (e x) ↔ FullPast r x) := by
  have futureMap : (possibleFuture r x).map e.toEmbedding = possibleFuture s (e x) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
    simp only [possibleFuture,Finset.mem_filter,Finset.mem_univ,true_and,same]
  have pastMap : (possiblePast r x).map e.toEmbedding = possiblePast s (e x) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
    simp only [possiblePast,Finset.mem_filter,Finset.mem_univ,true_and,same]
  have out : outDeg s (e x)=outDeg r x := congrArg Prod.fst (same x)
  have ins : inDeg s (e x)=inDeg r x := congrArg Prod.snd (same x)
  simp only [FullFuture,FullPast,←futureMap,←pastMap,Finset.card_map,out,ins,and_self]

/-- If the future of x and past of y cannot fit disjointly alongside x and y, x is before y. -/
theorem overlap_forces {r : Fin n → Fin n → Prop} [DecidableRel r]
    (irr : ∀ x,¬r x x) (tr : ∀ {x y z},r x y → r y z → r x z) {x y}
    (ne : x ≠ y) (large : n < outDeg r x + inDeg r y + 2) : r x y := by
  by_contra h
  have disj : Disjoint (future r x) (past r y) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    exact h (tr (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp ht).2)
  have sub : future r x ∪ past r y ⊆ (Finset.univ.erase x).erase y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · have a := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ a),Finset.mem_erase.mpr ⟨fun e => irr x (e ▸ a),by simp⟩⟩
    · have a := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun e => irr y (e ▸ a),Finset.mem_erase.mpr ⟨fun e => h (e ▸ a),by simp⟩⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin] at count
  change outDeg r x+inDeg r y≤n-1-1 at count
  have hn : 1<n := by
    by_contra! lo
    apply ne
    apply Fin.ext
    omega
  omega

#print axioms match_labels
#print axioms overlap_forces

end DeckLocal.Height
