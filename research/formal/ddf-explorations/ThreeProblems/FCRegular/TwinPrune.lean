import FCRegular.Regular

/-! A twelve-block pair core of maximum vertex degree eight contains ten blocks of codegree at most seven. -/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

private def through (H : Blocks 8) (x y : Fin 8) := (H.filter (x ∈ ·)).filter (y ∈ ·)

private theorem through_subset (H : Blocks 8) (x y : Fin 8) : through H x y ⊆ H :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

private theorem support_sum {B : Blocks 8} (hu : FourUniform B) (x y u v : Fin 8)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) :
    codegree B x y + codegree B u v ≤ B.card+1 := by
  let A := through B x y
  let C := through B u v
  have small : A ∩ C ⊆ {{x,y,u,v}} := by
    intro b hb
    obtain ⟨ha,hc⟩ := Finset.mem_inter.mp hb
    obtain ⟨hax,hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hax
    obtain ⟨hcu,hv⟩ := Finset.mem_filter.mp hc
    have hu' := (Finset.mem_filter.mp hcu).2
    have sub : ({x,y,u,v} : Finset (Fin 8)) ⊆ b := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption
    have equal := Finset.eq_of_subset_of_card_le sub (by simp [hu b hm,hxy,hxu,hxv,hyu,hyv,huv])
    exact Finset.mem_singleton.mpr equal.symm
  have hi := Finset.card_le_card small
  have hs : A ∪ C ⊆ B := Finset.union_subset (through_subset B x y) (through_subset B u v)
  have bound := Finset.card_le_card hs
  have both := Finset.card_union_add_card_inter A C
  simp only [Finset.card_singleton] at hi
  change A.card+C.card ≤ _
  omega

private theorem cap_subset {n c : ℕ} {A B : Blocks n} (h : A ⊆ B) (cap : Capped c B) : Capped c A := by
  intro x y hxy
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ h))).trans
    (cap x y hxy)

theorem ten_subcore_of_twelve (B : Blocks 8) (hu : FourUniform B) (hc : B.card=12)
    (deg : ∀ v,vertexDegree B v ≤ 8) : ∃ A ⊆ B,A.card=10 ∧ Capped 7 A := by
  have eleven : ∃ D ⊆ B,D.card=11 ∧ Capped 7 D := by
    by_cases ok : Capped 7 B
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0<B.card)
      exact ⟨B.erase b,Finset.erase_subset _ _,by simp [Finset.card_erase_of_mem hb,hc],
        cap_subset (Finset.erase_subset _ _) ok⟩
    · unfold Capped at ok
      push Not at ok
      obtain ⟨x,y,hxy,heavy⟩ := ok
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(through B x y).card from Nat.zero_lt_of_lt heavy)
      obtain ⟨hbx,hy⟩ := Finset.mem_filter.mp hb
      obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hbx
      have erased (z : Fin 8) (hz : z ∈ b) : vertexDegree (B.erase b) z ≤ 7 := by
        have he : (B.erase b).filter (z ∈ ·) = (B.filter (z ∈ ·)).erase b := by ext a; simp; tauto
        have hmem : b ∈ B.filter (z ∈ ·) := Finset.mem_filter.mpr ⟨hm,hz⟩
        have bound := deg z
        unfold vertexDegree at bound ⊢
        rw [he,Finset.card_erase_of_mem hmem]
        omega
      refine ⟨B.erase b,Finset.erase_subset _ _,by simp [Finset.card_erase_of_mem hm,hc],?_⟩
      intro u v huv
      by_contra! high
      have nd (z w : Fin 8) (hp : 7<codegree (B.erase b) z w) (i : Fin 8) (hi : i∈b) : i ≠ z := by
        rintro rfl
        have le : codegree (B.erase b) i w ≤ vertexDegree (B.erase b) i := Finset.card_filter_le _ _
        have small := erased i hi
        omega
      have rev := codegree_comm (B.erase b) v u
      have old : codegree (B.erase b) u v ≤ codegree B u v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
      have sum := support_sum hu x y u v hxy (nd u v high x hx) (nd v u (by omega) x hx)
        (nd u v high y hy) (nd v u (by omega) y hy) huv
      omega
  obtain ⟨D,sub,size,cap⟩ := eleven
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0<D.card)
  exact ⟨D.erase b,(Finset.erase_subset _ _).trans sub,by simp [Finset.card_erase_of_mem hb,size],
    cap_subset (Finset.erase_subset _ _) cap⟩

/-- Ten-block test specific to the bounded-degree pair cores. -/
def TenObstruction : Prop :=
  ∀ A : Blocks 8, FourUniform A → A.card=10 → (∀ v,vertexDegree A v ≤ 8) →
    Capped 7 A → ¬HasDeficientExtension A

theorem regular_impossible_from_ten
    (nine : Covers 8 9 FCExact.Eight.keep9.toList) (ten : TenObstruction)
    (ch : TriangleChart) (boundary : ch.NineBoundary) (H : Blocks 10)
    (hu : FourUniform H) (hc : H.card=20) (bad : HasDeficientExtension H)
    (reg : ∀ z,vertexDegree H z=8) : False := by
  have deg (x : Fin 10) (j : Fin 9) (z : Fin 8) :
      vertexDegree (deleteVertexFamily j (deleteVertexFamily x H)) z ≤ 8 := by
    have a := degree_delete_add_codegree (deleteVertexFamily x H) j z
    have b := degree_delete_add_codegree H x (j.succAbove z)
    rw [reg] at b
    omega
  have eliminate (x : Fin 10) (j : Fin 9) (B : Blocks 8)
      (sub : B ⊆ deleteVertexFamily j (deleteVertexFamily x H)) (card : B.card=10) (cap : Capped 7 B) : False := by
    obtain ⟨un,_,df⟩ := pair_core H hc hu bad reg x j
    exact ten B (fun b hb => un _ (sub hb)) card (fun z =>
      (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (deg x j z)) cap (deficient_subset sub df)
  obtain ⟨x,j,c,hp⟩ := regular_pair H hu hc reg (by
    intro x j
    obtain ⟨un,size,_⟩ := pair_core H hc hu bad reg x j
    have le : codegree H x (x.succAbove j) ≤ vertexDegree H x := Finset.card_filter_le _ _
    rw [reg] at le
    by_contra! high
    obtain ⟨B,hs,hsize,hcap⟩ := ten_subcore_of_twelve _ un (by omega) (deg x j)
    exact eliminate x j B hs hsize hcap)
  have cap : Capped 4 H := by
    have mc := hp.maximal
    have upper := hp.upper
    have reduce : c≤4 := by
      by_contra! low
      by_cases eq : c=5
      · subst c
        exact capped_five_excluded nine H hu hc bad reg mc (Fin.succAbove_ne x j).symm hp.exact
      · have enough : 10 ≤ (deleteVertexFamily j (deleteVertexFamily x H)).card := by
          have size := hp.core
          omega
        obtain ⟨A,sub,size⟩ := Finset.exists_subset_card_eq enough
        exact eliminate x j A sub size <| cap_subset sub (capped_delete (capped_delete
          (fun u v h => (mc u v h).trans upper) x) j)
    exact fun u v ne => (mc u v ne).trans reduce
  exact ch.excludes boundary H hu hc bad reg cap

#print axioms ten_subcore_of_twelve
#print axioms regular_impossible_from_ten

end ThreeProblems.FCRegular
