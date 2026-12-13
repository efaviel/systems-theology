import DeckLocal.IdealMinority
import DeckLocal.IdealRigidity
import DeckLocal.HeightProfiles

/-! A set of mutually incomparable exceptional ideals forms a single interval
of the inclusion order. Every partially incident row has the same exterior
future and is itself an ordinary column. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {C : Finset (Fin n)}

def IsExceptionClass (r : Fin n → Fin n → Prop) (C : Finset (Fin n)) : Prop :=
  (∀ z,z∉C → ComparableIdeal r z) ∧
  ∀ a∈C,∀ b∈C,a≠b → ¬∀ x,r x a → r x b

def rowMask (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) (x : Fin n) := C.filter (r x)

def partialRows (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) :=
  univ.filter fun x => 0<(rowMask r C x).card ∧ (rowMask r C x).card<C.card

theorem partial_witness {x : Fin n} (hx : x∈partialRows r C) :
    (∃ a∈C,r x a) ∧ (∃ b∈C,¬r x b) := by
  classical
  obtain ⟨pos,smaller⟩ := (mem_filter.mp hx).2
  obtain ⟨a,ha⟩ := card_pos.mp pos
  refine ⟨⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩,?_⟩
  by_contra! all
  have eqn : rowMask r C x=C := filter_eq_self.mpr all
  rw [eqn] at smaller
  exact smaller.false

theorem IsExceptionClass.outside_rows (cl : IsExceptionClass r C) {x y z : Fin n}
    (hx : x∈partialRows r C) (hy : y∈partialRows r C) (hz : z∉C) : r x z ↔ r y z := by
  have imp {u v : Fin n} (hu : u∈partialRows r C) (hv : v∈partialRows r C) (uz : r u z) : r v z := by
    by_contra vz
    obtain ⟨a,ha,va⟩ := (partial_witness hv).1
    obtain ⟨b,hb,ub⟩ := (partial_witness hu).2
    have za : ∀ w,r w z → r w a := ((cl.1 z hz) a).resolve_left (fun lo => vz (lo v va))
    have bz : ∀ w,r w b → r w z := ((cl.1 z hz) b).resolve_right (fun hi => ub (hi u uz))
    have ne : b≠a := fun e => ub (e ▸ za u uz)
    exact cl.2 b hb a ha ne (fun w h => za w (bz w h))
  exact ⟨imp hx hy,imp hy hx⟩

theorem IsExceptionClass.partial_ordinary (P : CausalSet (Fin n)) [DecidableRel P.before]
    (cl : IsExceptionClass P.before C) {x : Fin n} (hx : x∈partialRows P.before C) : x∉C := by
  intro xc
  obtain ⟨a,ac,xa⟩ := (partial_witness hx).1
  have ne : x≠a := fun e => P.irrefl a (e ▸ xa)
  exact cl.2 x xc a ac ne (fun _ h => P.trans h xa)

theorem row_split (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) (x : Fin n) :
    outDeg r x=(rowMask r C x).card+(rowMask r (univ\C) x).card := by
  classical
  have fullSet : C∪(univ\C)=univ := by ext z; simp
  have sep : Disjoint (rowMask r C x) (rowMask r (univ\C) x) :=
    disjoint_left.mpr (fun z a b => (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_filter.mp a).1)
  change (univ.filter (r x)).card=_
  calc
    _ = ((C∪(univ\C)).filter (r x)).card := congrArg (fun T : Finset (Fin n) => (T.filter (r x)).card) fullSet.symm
    _ = _ := by rw [filter_union]; exact card_union_of_disjoint sep

structure RegionAligned (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (C : Finset (Fin n)) : Prop where
  out_eq : ∀ x,outDeg r x=outDeg s x
  in_eq : ∀ x,inDeg r x=inDeg s x
  fixed : ∀ x y,y∉C → (r x y ↔ s x y)

theorem RegionAligned.mask_card (h : RegionAligned r s C) (x : Fin n) :
    (rowMask r C x).card=(rowMask s C x).card := by
  have eqn : rowMask r (univ\C) x=rowMask s (univ\C) x := by
    ext y
    by_cases mem : y∈C <;> simp [rowMask,mem,h.fixed]
  have deg := h.out_eq x
  rw [row_split r C x,row_split s C x,eqn] at deg
  exact Nat.add_right_cancel deg

theorem RegionAligned.nonpartial (h : RegionAligned r s C) {x : Fin n} (hx : x∉partialRows r C)
    (y : Fin n) : r x y ↔ s x y := by
  by_cases cy : y∈C
  · have sizes := h.mask_card x
    have eqn : rowMask r C x=rowMask s C x := by
      by_cases zero : (rowMask r C x).card=0
      · have left : rowMask r C x=∅ := card_eq_zero.mp zero
        have right : rowMask s C x=∅ := card_eq_zero.mp (sizes ▸ zero)
        exact left.trans right.symm
      have big : C.card≤(rowMask r C x).card := by
        by_contra! small
        exact hx (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero zero,small⟩)
      have a := Finset.eq_of_subset_of_card_le (filter_subset (r x) C) big
      have b := Finset.eq_of_subset_of_card_le (filter_subset (s x) C) (sizes ▸ big)
      exact a.trans b.symm
    have me : y∈rowMask r C x ↔ y∈rowMask s C x := eqn ▸ Iff.rfl
    simpa [rowMask,cy] using me
  · exact h.fixed x y cy

theorem IsExceptionClass.same_mode (cl : IsExceptionClass r C) {x y : Fin n}
    (hx : x∈partialRows r C) (hy : y∈partialRows r C) (degree : outDeg r x=outDeg r y) :
    (rowMask r C x).card=(rowMask r C y).card := by
  have outer : rowMask r (univ\C) x=rowMask r (univ\C) y := by
    ext z
    by_cases hz : z∈C
    · simp [rowMask,hz]
    · simp [rowMask,hz,cl.outside_rows hx hy hz]
  rw [row_split r C x,row_split r C y,outer] at degree
  exact Nat.add_right_cancel degree

#print axioms IsExceptionClass.outside_rows
#print axioms RegionAligned.nonpartial
#print axioms IsExceptionClass.same_mode

end DeckLocal.Ideal

