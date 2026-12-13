import DeckLocal.SeventeenDisconnectedChainEndpoint
import DeckLocal.SeventeenDisconnectedRaw

/-! A chain factor of admissible size always transports at the half-size
budget. Repeated internal ranks supply pairs of ineligible endpoints. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem chain_inactive {n t : ℕ} (f : Fin n → Color) (a : Fin (t+1) → Fin n)
    (cols : ∀ i,f (a i)=(t-i.val,i.val))
    (other : ∀ i,∃ y,y≠a i ∧ f y=f (a i)) :
    (activePoints f t).card+2*(t-1)≤n := by
  classical
  let i (z : Fin (t-1)) : Fin (t+1) := ⟨z.val+1,by omega⟩
  choose b diff cb using other
  let pick (p : Fin (t-1) × Bool) : Fin n := if p.2 then b (i p.1) else a (i p.1)
  have col (p : Fin (t-1) × Bool) : f (pick p)=(t-(p.1.val+1),p.1.val+1) := by
    cases p with
    | mk z flag =>
      cases flag
      · exact cols (i z)
      · exact (cb (i z)).trans (cols (i z))
  have inj : Function.Injective pick := by
    rintro ⟨z,s⟩ ⟨w,v⟩ eq
    have d := (col (z,s)).symm.trans ((congrArg f eq).trans (col (w,v)))
    have id : z=w := Fin.ext (Nat.succ.inj (congrArg Prod.snd d))
    subst w
    cases s <;> cases v
    · rfl
    · exact False.elim (diff (i z) eq.symm)
    · exact False.elim (diff (i z) eq)
    · rfl
  have sub : univ.image pick ⊆ univ.filter fun x => ¬active t (f x) := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [col]
    have := p.1.isLt
    change ¬(t≤t-(p.1.val+1) ∨ t≤p.1.val+1)
    omega
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
  have total := card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (p:=fun x => active t (f x))
  rw [card_univ,Fintype.card_fin] at total
  change (activePoints f t).card+_=n at total
  omega

theorem chain_factor {n k t : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (pos : 0<t) (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (fit : k≤n) (half : n/2+2≤k) (small : t+2≤k) {S : Set (Fin n)}
    (cut : matchesCut False False P.before S) (e : ChainRel t ≃r restrict P.before S) :
    ∃ T,matchesCut False False Q.before T ∧ Nonempty (ChainRel t ≃r restrict Q.before T) := by
  classical
  let a (i : Fin (t+1)) := (e i).val
  have cols (i) : color P.before (a i)=(t-i.val,i.val) :=
    (cut_color P cut (e i)).trans ((color_irrel (e i)).trans ((chart_color e i).trans (chain_color i)))
  by_cases some : ∃ i,∀ y,color P.before y=color P.before (a i) → y=a i
  · obtain ⟨i,unique⟩ := some
    have universal (y : S) (ne : y≠e i) : P.before (e i).val y.val ∨ P.before y.val (e i).val := by
      obtain ⟨j,rfl⟩ := e.surjective y
      have ij : i≠j := fun eq => ne (congrArg e eq.symm)
      exact (lt_or_gt_of_ne ij).imp e.map_rel_iff.mpr e.map_rel_iff.mpr
    have sz := Nat.card_congr e.toEquiv
    rw [Nat.card_fin] at sz
    change t+1=S.ncard at sz
    obtain ⟨T,ct,⟨g⟩⟩ := universal_factor P Q deck profile fit half cut (by omega) (e i) universal unique
    exact ⟨T,ct,⟨e.trans g⟩⟩
  push Not at some
  have others (i) : ∃ y,y≠a i ∧ color P.before y=color P.before (a i) := by
    obtain ⟨y,h,c⟩ := some i
    exact ⟨y,c,h⟩
  have inactive := chain_inactive (color P.before) a cols others
  have room : t+1+(activePoints (color P.before) t).card/2≤k := by omega
  have c : a∈copies (chainShape t) P.before := mem_copies.mpr
    ⟨Subtype.val_injective.comp e.injective,fun _ _ => decide_eq_decide.mpr e.map_rel_iff⟩
  have raw : ChainHit P t := ⟨a,mem_filter.mpr ⟨c,by simpa using cols 0⟩,congrArg Prod.snd (cols (Fin.last t))⟩
  exact factor_of_chain_hit (chain_transfer_under_active P Q pos profile deck fit room raw)

#print axioms chain_factor

end DeckLocal.Seventeen
