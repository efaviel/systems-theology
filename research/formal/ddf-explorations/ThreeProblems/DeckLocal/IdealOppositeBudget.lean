import DeckLocal.IdealThreeByThree

/-! Two incomparable principal ideals can be reconstructed independently of
ambient order when the opposite exceptions have sufficiently small cardinality
or use sufficiently few past degrees. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem crossing_row_exception {n : ℕ} {r : Fin n → Fin n → Prop} {x b c d : Fin n}
    (xc : r x c) (xd : ¬r x d) (bd : r b d) (bc : ¬r b c) : x∈exceptionalIdeals (flipRel r) := by
  classical
  by_contra outside
  rcases ordinary_of_notMem outside b with bx|xb
  · exact xd (bx d bd)
  · exact bc (xb c xc)

theorem opposite_subset_partial {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r] :
    exceptionalIdeals (flipRel r)⊆partialRows r (exceptionalIdeals r) := by
  classical
  intro x hx
  obtain ⟨y,_,xy,yx⟩ := exceptional_neighbor hx
  obtain ⟨c,xc,yc⟩ : ∃ c,r x c ∧ ¬r y c := by by_contra! all; exact xy all
  obtain ⟨d,yd,xd⟩ : ∃ d,r y d ∧ ¬r x d := by by_contra! all; exact yx all
  have hc : c∈exceptionalIdeals r := crossing_row_exception (r := flipRel r) xc yc yd xd
  have hd : d∈exceptionalIdeals r := crossing_row_exception (r := flipRel r) yd xd xc yc
  exact partial_of_witnesses hc hd xc xd

theorem partial_eq_opposite {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (small : (exceptionalIdeals r).card≤3) :
    partialRows r (exceptionalIdeals r)=exceptionalIdeals (flipRel r) :=
  Finset.Subset.antisymm (partial_is_opposite small) opposite_subset_partial

theorem two_ideals_by_opposite {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (hkn : k≤n) (hk : 3≤k)
    (room : (exceptionalIdeals (flipRel P.before)).card+5≤2*k ∨
      2*(((exceptionalIdeals (flipRel P.before)).image (inDeg P.before)).card-1)+3≤k)
    (c d : Fin n) (comp : ComparableOutside P.before c d) : Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let iso := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x :=
    (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x :=
    (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have localIso : Nonempty (P.before ≃r R.before) := by
    by_cases has : ∃ a b,Crossing P.before a b c d
    · obtain ⟨a,b,sq⟩ := has
      have h : TwoColumns P.before R.before c d :=
        ⟨sq.cols,outgoing,incoming,fun x y yc yd => (fixed y (comp y yc yd) x).symm⟩
      let F := exceptionalIdeals (flipRel P.before)
      let U := F.image (inDeg P.before)
      have left {x : Fin n} (h : x∈exclusive P.before c d) : x∈F :=
        crossing_row_exception (mem_exclusive.mp h).1 (mem_exclusive.mp h).2 sq.bd sq.bc
      have right {x : Fin n} (h : x∈exclusive P.before d c) : x∈F :=
        crossing_row_exception (mem_exclusive.mp h).1 (mem_exclusive.mp h).2 sq.ac sq.ad
      have lcode {x : Fin n} (h : x∈exclusive P.before c d) : inDeg P.before x∈U :=
        Finset.mem_image.mpr ⟨x,left h,rfl⟩
      have rcode {x : Fin n} (h : x∈exclusive P.before d c) : inDeg P.before x∈U :=
        Finset.mem_image.mpr ⟨x,right h,rfl⟩
      let A := lost P.before R.before c
      let B := lost R.before P.before c
      let C := kept P.before R.before c d
      let D := kept P.before R.before d c
      have ca : ∀ x∈A,inDeg P.before x∈U := fun x hx => lcode (mem_exclusive.mpr
        ⟨(h.loss_data hx).1,(h.loss_data hx).2.1⟩)
      have cb : ∀ x∈B,inDeg P.before x∈U := fun x hx => rcode (mem_exclusive.mpr
        ⟨(h.swap.loss_data hx).2.2.2,(h.swap.loss_data hx).2.2.1⟩)
      have cc : ∀ x∈C,inDeg P.before x∈U := fun x hx => lcode (mem_exclusive.mpr
        ⟨(mem_kept.mp hx).1,(mem_kept.mp hx).2.1⟩)
      have cd : ∀ x∈D,inDeg P.before x∈U := fun x hx => rcode (mem_exclusive.mpr
        ⟨(mem_kept.mp hx).1,(mem_kept.mp hx).2.1⟩)
      have ab : A.card=B.card := h.equal_losses
      have dims : A.card+C.card+(B.card+D.card)≤F.card := by
        have sep : Disjoint (exclusive P.before c d) (exclusive P.before d c) :=
          disjoint_left.mpr (fun x hx hy => (mem_exclusive.mp hx).2 (mem_exclusive.mp hy).1)
        have cover : exclusive P.before c d ∪ exclusive P.before d c⊆F := union_subset (fun _ => left) (fun _ => right)
        have cnt := card_le_card cover
        obtain ⟨a1,a2⟩ := h.exclusive_parts
        rwa [card_union_of_disjoint sep,a1,a2] at cnt
      change F.card+5≤2*k ∨ 2*(U.card-1)+3≤k at room
      have near : min A.card (U.card-1)+3≤k := by omega
      by_cases eqn : outDeg P.before c=outDeg P.before d ∧ inDeg P.before c=inDeg P.before d
      · have eq := exclusive_same eqn.2
        obtain ⟨u,v⟩ := h.exclusive_parts
        have cdSize : C.card=D.card := by
          change (exclusive P.before c d).card=A.card+C.card at u
          change (exclusive P.before d c).card=B.card+D.card at v
          omega
        have close : min A.card (U.card-1)+min C.card (U.card-1)+3≤k := by omega
        have dich := fork_palette_disjunction A B C D (inDeg P.before) U ab cdSize ca cb cc cd
          (fun i j ij => h.vanish i j ((fork_power_eq deck hkn i j (by omega)).trans (fork_congr iso i j).symm))
        rcases dich with same|flip
        · exact h.iso_of_matched P.toCausalSet comp same
        · exact h.iso_of_kept P sq comp eqn.1 eqn.2 flip
      · obtain ⟨b,sep⟩ : ∃ b,upperDegree P.before b c≠upperDegree P.before b d := by
          by_cases o : outDeg P.before c=outDeg P.before d
          · exact ⟨false,fun z => eqn ⟨o,z⟩⟩
          · exact ⟨true,o⟩
        apply h.iso_of_matched P.toCausalSet comp
        apply matched_bounded A B (inDeg P.before) U ab ca cb
        intro i hi
        exact h.matched_power b i sep ((upperProbe_deck deck hkn (by omega) b i (by omega)).trans
          (upperProbe_congr iso b i).symm)
    · exact ⟨⟨Equiv.refl _,fun {x y} => fixed y (all_comparable comp has y) x⟩⟩
  obtain ⟨f⟩ := localIso
  exact ⟨f.trans iso⟩

theorem nine_two_thirteen {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (small : (exceptionalIdeals (flipRel P.before)).card≤13 ∨
      ((exceptionalIdeals (flipRel P.before)).image (inDeg P.before)).card≤4)
    (c d : Fin n) (comp : ComparableOutside P.before c d) : Nonempty (P.before ≃r Q.before) :=
  two_ideals_by_opposite P Q five.2.2.2.1 deck lo (by decide) (by omega) c d comp

theorem named_pair_of_two {n : ℕ} {r : Fin n → Fin n → Prop} (x : Fin n)
    (small : (exceptionalIdeals r).card≤2) : ∃ c d,ComparableOutside r c d := by
  classical
  by_contra! missing
  have avoid (c d : Fin n) : ∃ y,y≠c ∧ y≠d ∧ ¬ComparableIdeal r y := by
    by_contra! nested
    exact missing c d nested
  have floor := three_of_avoid x r avoid
  omega

theorem nine_collision_two_requires_fourteen {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) (small : (exceptionalIdeals P.before).card≤2) :
    14≤(exceptionalIdeals (flipRel P.before)).card ∧
      5≤((exceptionalIdeals (flipRel P.before)).image (inDeg P.before)).card := by
  obtain ⟨c,d,comp⟩ := named_pair_of_two P.bot small
  have blocked (room : (exceptionalIdeals (flipRel P.before)).card≤13 ∨
      ((exceptionalIdeals (flipRel P.before)).image (inDeg P.before)).card≤4) : False :=
    apart (Or.inl (nine_two_thirteen P Q lo five deck room c d comp))
  exact ⟨Nat.lt_of_not_ge (fun a => blocked (Or.inl a)),Nat.lt_of_not_ge (fun b => blocked (Or.inr b))⟩

#print axioms nine_collision_two_requires_fourteen
#print axioms two_ideals_by_opposite
#print axioms nine_two_thirteen

end DeckLocal.Ideal
