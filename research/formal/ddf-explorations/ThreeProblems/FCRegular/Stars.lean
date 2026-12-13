import FCRegular.Normalize

/-!
# Saturated triples in an eight-regular family

A triple shared by five blocks occupies five of the eight incidences of each
of its vertices. Two distinct such triples must be disjoint. At maximum
codegree five, each triple also determines its two missing fourth vertices.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch

set_option maxHeartbeats 1600000

abbrev Point := Fin 10
abbrev Points := Finset Point

def star (H : Blocks 10) (T : Points) : Blocks 10 := H.filter (T ⊆ ·)

def Saturated (H : Blocks 10) (T : Points) : Prop :=
  T.card = 3 ∧ 5 ≤ (star H T).card

def FanAway (H : Blocks 10) (P T : Points) : Prop :=
  T.card = 3 ∧ P.card = 2 ∧ Disjoint T P ∧
    ∀ z ∉ P, z ∉ T → insert z T ∈ H

def missingFourth (H : Blocks 10) (T : Points) : Points :=
  Finset.univ.filter fun z => ∀ a ∈ star H T, z ∉ a

theorem star_le_codegree (H : Blocks 10) {T : Points} {x y : Point} (hx : x ∈ T) (hy : y ∈ T) :
    (star H T).card ≤ codegree H x y := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hh,ht⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh,ht hx⟩,ht hy⟩

private theorem star_le_five {H : Blocks 10} (cap : Capped 5 H) {T : Points} (ht : T.card = 3) :
    (star H T).card ≤ 5 := by
  obtain ⟨x,y,z,hxy,_,_,hT⟩ := Finset.card_eq_three.mp ht
  exact (star_le_codegree H (x := x) (y := y) (by simp [hT]) (by simp [hT])).trans (cap x y hxy)

private theorem fan_members {H : Blocks 10} (cap : Capped 5 H) {P T : Points} (h : FanAway H P T) :
    let choices := Finset.univ \ (T ∪ P)
    choices.card = 5 ∧ star H T = choices.image (fun z => insert z T) := by
  obtain ⟨hT,hP,hdis,hm⟩ := h
  let choices : Points := Finset.univ \ (T ∪ P)
  have hc : choices.card = 5 := by
    dsimp only [choices]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdis,hT,hP]
    decide
  have inj : Set.InjOn (fun z => insert z T) choices := by
    intro a ha b hb he
    have hnot := (Finset.mem_sdiff.mp ha).2
    change insert a T = insert b T at he
    have ha' : a ∈ insert b T := by rw [← he]; exact Finset.mem_insert_self a T
    rcases Finset.mem_insert.mp ha' with e | e
    · exact e
    · exact (hnot (Finset.mem_union_left _ e)).elim
  have sub : choices.image (fun z => insert z T) ⊆ star H T := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    have hn := (Finset.mem_sdiff.mp hz).2
    exact Finset.mem_filter.mpr ⟨hm z (fun e => hn (Finset.mem_union_right _ e))
      (fun e => hn (Finset.mem_union_left _ e)),Finset.subset_insert _ _⟩
  refine ⟨hc, (Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [Finset.card_image_of_injOn inj,hc]
  exact star_le_five cap hT

theorem fan_character {H : Blocks 10} (cap : Capped 5 H) {P T : Points} (h : FanAway H P T) :
    Saturated H T ∧ missingFourth H T = P := by
  obtain ⟨hc,he⟩ := fan_members cap h
  let Q : Points := Finset.univ \ (T ∪ P)
  change Q.card = 5 at hc
  have sat : Saturated H T := by
    refine ⟨h.1,?_⟩
    rw [he]
    have f : ∀ a ∈ Q, a ∉ T := fun a ha hn => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ hn)
    rw [Finset.card_image_of_injOn (show Set.InjOn (fun z => insert z T) Q by
      intro a ha b _ hab
      change insert a T = insert b T at hab
      have hm : a ∈ insert b T := by rw [← hab]; exact Finset.mem_insert_self a T
      exact (Finset.mem_insert.mp hm).resolve_right (f a ha)),hc]
  refine ⟨sat,?_⟩
  ext z
  constructor
  · intro hz
    have avoid := (Finset.mem_filter.mp hz).2
    by_contra hzP
    by_cases hzT : z ∈ T
    · have hfive := sat.2
      obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < (star H T).card)
      exact avoid s hs ((Finset.mem_filter.mp hs).2 hzT)
    · have hH := h.2.2.2 z hzP hzT
      exact avoid (insert z T) (Finset.mem_filter.mpr ⟨hH,Finset.subset_insert _ _⟩)
        (Finset.mem_insert_self _ _)
  · intro hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro a ha hza
    rw [he] at ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_insert.mp hza with rfl | hzt
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ hz)
    · exact Finset.disjoint_left.mp h.2.2.1 hzt hz

theorem saturated_disjoint {H : Blocks 10} (hU : FourUniform H) (hdeg : ∀ z, vertexDegree H z = 8)
    {S T : Points} (hs : Saturated H S) (ht : Saturated H T) (hne : S ≠ T) :
    Disjoint S T := by
  have hfour : 4 ≤ (S ∪ T).card := by
    have hn : S ≠ S ∪ T := by
      intro h
      have hsub : T ⊆ S := h ▸ Finset.subset_union_right (s₁ := S) (s₂ := T)
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hs.1,ht.1])).symm
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,hn⟩)
    have hs3 := hs.1
    omega
  have cap : (star H S ∩ star H T).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have same : ∀ f ∈ star H S ∩ star H T, S ∪ T = f := by
      intro f hf
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hf
      obtain ⟨hH,hS⟩ := Finset.mem_filter.mp ha
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset hS (Finset.mem_filter.mp hb).2) ?_
      rw [hU f hH]
      exact hfour
    exact (same a ha).symm.trans (same b hb)
  refine Finset.disjoint_left.mpr ?_
  intro v hv hw
  have inc : star H S ∪ star H T ⊆ H.filter (v ∈ ·) := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨hH,hS⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hH,hS hv⟩
    · obtain ⟨hH,hT⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hH,hT hw⟩
  have card := Finset.card_le_card inc
  change _ ≤ vertexDegree H v at card
  rw [hdeg] at card
  have eq := Finset.card_union_add_card_inter (star H S) (star H T)
  have h1 := hs.2
  have h2 := ht.2
  omega

end ThreeProblems.FCRegular
