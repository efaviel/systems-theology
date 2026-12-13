import DeckLocal.ComponentsParallelData
import DeckLocal.ComponentsOrdinal

/-! Cancelling all size-unrestricted invariant data across an arbitrary common ordinal end factor. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem degree_ordinal (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b] :
    degreeProfile (join True False a b)=
      (degreeProfile a).map (fun d => (d.1+Fintype.card B,d.2))+
      (degreeProfile b).map (fun d => (d.1,Fintype.card A+d.2)) := by
  classical
  unfold degreeProfile
  rw [←univ_disjSum_univ,val_disjSum,Multiset.map_disjSum]
  simp [out_left,in_left,out_right,in_right,Multiset.map_map]

private theorem degree_cancel {a : A → A → Prop} {b : B → B → Prop} {c : C → C → Prop}
    [DecidableRel a] [DecidableRel b] [DecidableRel c] (same : Nat.card B=Nat.card C)
    (d : degreeProfile (join True False a b)=degreeProfile (join True False a c)) : degreeProfile b=degreeProfile c := by
  rw [degree_ordinal,degree_ordinal] at d
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at same
  rw [same] at d
  have rem := add_left_cancel d
  have inv := congrArg (Multiset.map (fun z : ℕ×ℕ => (z.1,z.2-Fintype.card A))) rem
  simpa [Multiset.map_map,Function.comp_def] using inv

private theorem ord_ll (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b]
    (x y : A) : (intervalPoints (join True False a b) (.inl x) (.inl y)).card=(intervalPoints a x y).card := by
  classical
  unfold intervalPoints
  rw [filter_sum_card]
  simp [join]
  exact filter_card_irrel _ _ _ _

private theorem ord_rr (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b]
    (x y : B) : (intervalPoints (join True False a b) (.inr x) (.inr y)).card=(intervalPoints b x y).card := by
  classical
  unfold intervalPoints
  rw [filter_sum_card]
  simp [join]
  exact filter_card_irrel _ _ _ _

private theorem ord_lr (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b]
    (x : A) (y : B) : (intervalPoints (join True False a b) (.inl x) (.inr y)).card=outDeg a x+inDeg b y := by
  classical
  unfold intervalPoints outDeg inDeg
  rw [filter_sum_card]
  simp [join]

def crossBin (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b] (j : ℕ) :=
  (univ.filter fun xy : A×B => outDeg a xy.1+inDeg b xy.2=j).card

theorem cross_congr (a : A → A → Prop) [DecidableRel a] {b : B → B → Prop} {c : C → C → Prop}
    [DecidableRel b] [DecidableRel c] (degree : degreeProfile b=degreeProfile c) (j : ℕ) :
    crossBin a b j=crossBin a c j := by
  classical
  obtain ⟨e,lab⟩ := Separation.degree_alignment b c degree
  let f := Equiv.prodCongr (Equiv.refl A) e
  apply card_bij (fun xy _ => f xy)
  · rintro ⟨x,y⟩ h
    apply mem_filter.mpr
    exact ⟨mem_univ _,(congrArg (outDeg a x+·) (lab y).2).trans (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ same => f.injective same
  · intro z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective z
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,(congrArg (outDeg a x+·) (lab y).2).symm.trans (mem_filter.mp hz).2⟩,rfl⟩

theorem bins_ordinal (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b] (t : ℕ) :
    intervalAbundance (join True False a b) t=intervalAbundance a t+intervalAbundance b t+crossBin a b t := by
  classical
  let L : A×A ↪ (A⊕B)×(A⊕B) := ⟨fun z => (.inl z.1,.inl z.2),fun _ _ h => Prod.ext
    (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  let R : B×B ↪ (A⊕B)×(A⊕B) := ⟨fun z => (.inr z.1,.inr z.2),fun _ _ h => Prod.ext
    (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩
  let D : A×B ↪ (A⊕B)×(A⊕B) := ⟨fun z => (.inl z.1,.inr z.2),fun _ _ h => Prod.ext
    (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩
  let F := univ.filter fun z : A×A => a z.1 z.2 ∧ (intervalPoints a z.1 z.2).card=t
  let G := univ.filter fun z : B×B => b z.1 z.2 ∧ (intervalPoints b z.1 z.2).card=t
  let H := univ.filter fun z : A×B => outDeg a z.1+inDeg b z.2=t
  let p := join True False a b
  let U := univ.filter fun z : (A⊕B)×(A⊕B) => p z.1 z.2 ∧ (intervalPoints p z.1 z.2).card=t
  have la (z : A×A) : L z=(.inl z.1,.inl z.2) := rfl
  have ra (z : B×B) : R z=(.inr z.1,.inr z.2) := rfl
  have da (z : A×B) : D z=(.inl z.1,.inr z.2) := rfl
  have partition : U=F.map L ∪ G.map R ∪ H.map D := by
    ext z
    rcases z with ⟨u|i,v|j⟩ <;>
      simp only [U,p,F,G,H,mem_union,mem_map,mem_filter,mem_univ,true_and,la,ra,da,ord_ll,ord_lr,ord_rr] <;>
      simp [join,Prod.exists]
  have dis : Disjoint (F.map L) (G.map R) := by
    apply disjoint_left.mpr
    rintro z hl hr
    obtain ⟨u,_,rfl⟩ := mem_map.mp hl
    obtain ⟨v,_,eq⟩ := mem_map.mp hr
    rw [ra,la] at eq
    exact Sum.inr_ne_inl (Prod.mk.inj eq).1
  have dc : Disjoint (F.map L ∪ G.map R) (H.map D) := by
    apply disjoint_left.mpr
    intro z both hc
    obtain ⟨v,_,rfl⟩ := mem_map.mp hc
    rcases mem_union.mp both with l|r
    · obtain ⟨u,_,eq⟩ := mem_map.mp l
      rw [la,da] at eq
      exact Sum.inl_ne_inr (Prod.mk.inj eq).2
    · obtain ⟨u,_,eq⟩ := mem_map.mp r
      rw [ra,da] at eq
      exact Sum.inr_ne_inl (Prod.mk.inj eq).1
  change U.card=F.card+G.card+H.card
  rw [partition,card_union_of_disjoint dc,card_union_of_disjoint dis,card_map,card_map,card_map]

/-- A shared initial ordinal factor cancels ordered degrees, every interval
bin, all chain and antichain counts and every induced deck through k. -/
theorem ordinal_remainders {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] {S : Set A} {T : Set B} {k : ℕ} (size : Nat.card A=Nat.card B)
    (hs : matchesCut True False r S) (ht : matchesCut True False s T)
    (shared : restrict r S ≃r restrict s T) (hom : Deletion.HomogeneousCounts r s)
    (degs : degreeProfile r=degreeProfile s) (bins : ∀ j,intervalAbundance r j=intervalAbundance s j)
    (decks : CountsThrough k r s) :
    Deletion.HomogeneousCounts (restrict r Sᶜ) (restrict s Tᶜ) ∧
      degreeProfile (restrict r Sᶜ)=degreeProfile (restrict s Tᶜ) ∧
      (∀ j,intervalAbundance (restrict r Sᶜ) j=intervalAbundance (restrict s Tᶜ) j) ∧
      CountsThrough k (restrict r Sᶜ) (restrict s Tᶜ) := by
  classical
  let e := cutIso hs
  let f := (joinCongr True False shared (RelIso.refl (restrict s Tᶜ))).trans (cutIso ht)
  have h := Deletion.homogeneous_congr e.symm f.symm hom
  have eq : S.ncard=T.ncard := Nat.card_congr shared.toEquiv
  have bal : Sᶜ.ncard=Tᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,size,eq]
  have d := degree_cancel bal ((degreeProfile_congr e).trans (degs.trans (degreeProfile_congr f).symm))
  refine ⟨(Deletion.homogeneous_join_iff _ True False).mp h,d,?_,strip_common hs ht shared decks⟩
  intro j
  have z := (intervalAbundance_congr e j).trans ((bins j).trans (intervalAbundance_congr f j).symm)
  rw [bins_ordinal,bins_ordinal,cross_congr _ d] at z
  omega

private def flipEmbedding {I X : Type} (p : I → I → Prop) (r : X → X → Prop) :
    (p ↪r flipRel r) ≃ (flipRel p ↪r r) where
  toFun f := ⟨f.toEmbedding,fun {_ _} => f.map_rel_iff⟩
  invFun f := ⟨f.toEmbedding,fun {_ _} => f.map_rel_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] [Fintype B] in
theorem homogeneous_flip {r : A → A → Prop} {s : B → B → Prop} (h : Deletion.HomogeneousCounts r s) :
    Deletion.HomogeneousCounts (flipRel r) (flipRel s) := by
  intro I inst p hp
  have rev : Deletion.Homogeneous (flipRel p) := hp.elim
    (fun dense => Or.inl (fun x y ne => (dense x y ne).symm)) (fun flat => Or.inr (fun x y => flat y x))
  exact (Nat.card_congr (flipEmbedding p r)).trans ((h I (flipRel p) rev).trans (Nat.card_congr (flipEmbedding p s)).symm)

theorem final_ordinal_remainders {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] {S : Set A} {T : Set B} {k : ℕ} (size : Nat.card A=Nat.card B)
    (hs : matchesCut False True r S) (ht : matchesCut False True s T)
    (shared : restrict r S ≃r restrict s T) (hom : Deletion.HomogeneousCounts r s)
    (degs : degreeProfile r=degreeProfile s) (bins : ∀ j,intervalAbundance r j=intervalAbundance s j)
    (decks : CountsThrough k r s) :
    Deletion.HomogeneousCounts (restrict r Sᶜ) (restrict s Tᶜ) ∧
      degreeProfile (restrict r Sᶜ)=degreeProfile (restrict s Tᶜ) ∧
      (∀ j,intervalAbundance (restrict r Sᶜ) j=intervalAbundance (restrict s Tᶜ) j) ∧
      CountsThrough k (restrict r Sᶜ) (restrict s Tᶜ) := by
  classical
  have ds : matchesCut True False (flipRel r) S := fun x hx y hy => ⟨(hs x hx y hy).2,(hs x hx y hy).1⟩
  have dt : matchesCut True False (flipRel s) T := fun x hx y hy => ⟨(ht x hx y hy).2,(ht x hx y hy).1⟩
  have dg := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degs).trans (degreeProfile_flip s).symm)
  have iv (j) := (intervalAbundance_flip r j).trans ((bins j).trans (intervalAbundance_flip s j).symm)
  obtain ⟨h,d,i,c⟩ := ordinal_remainders size ds dt (relIsoFlip shared) (homogeneous_flip hom) dg iv (counts_flip decks)
  exact ⟨homogeneous_flip h,(degreeProfile_flip (restrict (flipRel r) Sᶜ)).trans
    ((congrArg dualDegreeProfile d).trans (degreeProfile_flip (restrict (flipRel s) Tᶜ)).symm),
    fun j => (intervalAbundance_flip (restrict r Sᶜ) j).symm.trans ((i j).trans (intervalAbundance_flip (restrict s Tᶜ) j)),
    counts_flip c⟩

#print axioms ordinal_remainders
#print axioms final_ordinal_remainders

end DeckLocal.Components
