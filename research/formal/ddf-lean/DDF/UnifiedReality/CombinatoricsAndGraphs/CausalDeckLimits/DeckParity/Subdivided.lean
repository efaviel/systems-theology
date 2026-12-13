import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.SignedFaces

/-!
# The subdivided signed core

The left part contains the branch faces and one midpoint for each singleton
pair. The right part contains one midpoint for each ordinary incidence and a
neighbor for each endpoint of each singleton pair. These definitions give a
length-two path per incidence and a length-four path per singleton pair.

The only hypothesis for transport is a pair of distinct labels. No condition
on the tail lengths or any recovery of the branch faces is used here.
-/

namespace DeckParity

variable {α : Type*} [LinearOrder α] [Fintype α]

abbrev Vertex (α : Type*) [Fintype α] (ε : Bit) := {x : Face α // Core ε x}
abbrev Incidence (α : Type*) [LinearOrder α] [Fintype α] (ε : Bit) :=
  {p : Vertex α ε × Vertex α ε // Down p.1.val p.2.val}

abbrev Left (α : Type*) [Fintype α] (ε : Bit) := Vertex α ε ⊕ α
abbrev Right (α : Type*) [LinearOrder α] [Fintype α] (ε : Bit) :=
  Incidence α ε ⊕ (α × Bit)

variable {ε : Bit}

/-- Missing relation on the two parts, before attaching the long tails. -/
def Missing : Left α ε → Right α ε → Prop
  | .inl x, .inl e => x = e.val.1 ∨ x = e.val.2
  | .inr _, .inl _ => False
  | .inl x, .inr q => x.val = ({q.1}, q.2)
  | .inr i, .inr q => i = q.1

/-- A tail starts at a positive singleton, with sign exponent zero. -/
def Port : Left α ε → α → Prop
  | .inl x, i => x.val = ({i}, 0)
  | .inr _, _ => False

variable (ε) {a b : α} (hab : a ≠ b)

def swapIncidence : Incidence α ε ≃ Incidence α (ε + 1) :=
  (Equiv.prodCongr (swapCore ε hab) (swapCore ε hab)).subtypeEquiv
    (fun p => (down_relabel (Equiv.swap a b) p.1.val p.2.val).symm)

def swapLeft : Left α ε ≃ Left α (ε + 1) :=
  Equiv.sumCongr (swapCore ε hab) (Equiv.swap a b)

def swapRight : Right α ε ≃ Right α (ε + 1) :=
  Equiv.sumCongr (swapIncidence ε hab)
    (Equiv.prodCongr (Equiv.swap a b) (Equiv.refl _))

theorem swapCore_singleton (x : Vertex α ε) (i : α) (c : Bit) :
    (swapCore ε hab x).val = ({Equiv.swap a b i}, c) ↔ x.val = ({i}, c) := by
  rw [← relabel_singleton]
  exact (signedPerm (Equiv.swap a b)).injective.eq_iff

theorem swapLeft_port (x : Left α ε) (i : α) :
    Port (swapLeft ε hab x) (Equiv.swap a b i) ↔ Port x i := by
  cases x with
  | inl x => exact swapCore_singleton ε hab x i 0
  | inr _ => exact Iff.rfl

theorem swap_missing (x : Left α ε) (y : Right α ε) :
    Missing (swapLeft ε hab x) (swapRight ε hab y) ↔ Missing x y := by
  rcases x with x | i <;> rcases y with e | ⟨j, c⟩
  · exact or_congr (swapCore ε hab).injective.eq_iff (swapCore ε hab).injective.eq_iff
  · exact swapCore_singleton ε hab x j c
  · exact Iff.rfl
  · exact (Equiv.swap a b).injective.eq_iff

end DeckParity
