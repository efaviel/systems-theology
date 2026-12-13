import DeckLocal.EightAtSeventeenBlocks
import DeckLocal.EightAtSeventeenPackets

/-! Compact certificates for full simultaneous permutations of a collection
of roles, including several independently permuted blocks. -/

namespace DeckLocal.EightAtSeventeen.Symmetry

open Evidence DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def role (d t j z : ℕ) (u : Fin d) (v : Fin t) (w : Fin j) : V :=
  ⟨(z >>> (3*((u.val*t+v.val)*j+w.val)))%8,Nat.mod_lt _ (by decide)⟩

def tests (d t j z : ℕ) (codes : List ℕ) : Bool :=
  let port := role d t j z
  let acts := fun (p : ℕ) (e : Fin d → Fin j → Fin j) =>
    ∀ u v w, digit p (port u v w) = port u v (e u w)
  decide (∀ i : V, ∃ u v w, port u v w = i) &&
  decide (∀ u j l, (∀ v, port u v j = port u v l) → j = l) &&
  decide (∀ p ∈ codes, ∃ e : Fin d → Fin j → Fin j, (∀ u, Function.Injective (e u)) ∧ acts p e) &&
  decide (∀ e : Fin d → Fin j → Fin j, (∀ u, Function.Injective (e u)) → ∃ p ∈ codes, acts p e)

theorem blocks {a d t j z : ℕ} {codes : List ℕ} (full : fullCover a codes = true)
    (good : codes.all (valid a) = true) (check : tests d t j z codes = true) :
    IndependentBlocks (Rel a) (role d t j z) := by
  obtain ⟨h,has⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨h,acts⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨covers,apart⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true covers,of_decide_eq_true apart,?_,?_⟩
  · intro g
    obtain ⟨p,hp,eq⟩ := list_autos full g
    obtain ⟨e,inj,act⟩ := of_decide_eq_true acts p hp
    exact ⟨fun u => Equiv.ofBijective (e u) ⟨inj u,Finite.surjective_of_injective (inj u)⟩,
      fun u v w => (eq _).trans (act u v w)⟩
  · intro e
    obtain ⟨p,hp,act⟩ := of_decide_eq_true has (fun u => e u) (fun u => (e u).injective)
    exact ⟨autoOf a p ((List.all_eq_true.mp good) _ hp),act⟩

structure Packet where
  data : Packets.Packet
  blocks : ℕ
  roles : ℕ
  width : ℕ
  layout : ℕ

def accepted (q : Packet) : Bool :=
  let p := q.data
  (p.shape == FiveRows.get8 p.index) && anchored p.shape p.base p.vertices p.group &&
    tests q.blocks q.roles q.width q.layout p.group && decide (p.base+q.width ≤ 9)

theorem reconstruct {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (hkn : 9 ≤ n) (q : Packet) (ok : accepted q = true)
    (free : TwinFree (Rel (FiveRows.get8 q.data.index))) (cr : Fin n → V) (onto : Function.Surjective cr)
    (pull : ∀ x y, r x y ↔ Rel (FiveRows.get8 q.data.index) (cr x) (cr y)) : Nonempty (r ≃r s) := by
  obtain ⟨h,room⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,check⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨row,anch⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,_⟩ := Bool.and_eq_true_iff.mp anch
  obtain ⟨p,_⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨full,good⟩ := Bool.and_eq_true_iff.mp p
  rw [← beq_iff_eq.mp row] at free pull
  apply traced_reconstruct deck hkn free cr onto pull (traced_of_certificate anch) (by decide)
    (b := Fintype.card (Fin q.width)) (by simpa only [Fintype.card_fin] using of_decide_eq_true room)
  exact (blocks full good check).separator

#print axioms reconstruct

end DeckLocal.EightAtSeventeen.Symmetry
