import OrderedClasses

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 2400000

/-- On seven labels keep all four-sets through the common pair except
    the set made from the common pair and one forbidden pair. -/
def seven (p : Prefix 7) : Families 7 :=
  Finset.univ.filter fun s => s.card = 4 ∧ anchors p ⊆ s ∧ s ≠ support p

theorem sevenMem (p : Prefix 7) (s : Ground 7) :
    s ∈ seven p ↔ s.card = 4 ∧ anchors p ⊆ s ∧ s ≠ support p := by
  simp [seven]

theorem common (p : Prefix 7) (x : Fin 7) :
    x ∈ anchors p ↔ ∀ s ∈ seven p, x ∈ s := by
  constructor
  · exact fun hx _ hs => ((sevenMem _ _).mp hs).2.1 hx
  · intro all
    have high : 2 ≤ ((support p)ᶜ.erase x).card := by
      have c : ((support p)ᶜ).card = 3 := by
        rw [Finset.card_compl,Fintype.card_fin,supportCard]
      by_cases h : x ∈ (support p)ᶜ
      · rw [Finset.card_erase_of_mem h,c]
      · rw [Finset.erase_eq_of_notMem h,c]
        decide
    obtain ⟨u,sub,c⟩ := Finset.exists_subset_card_eq high
    have dis : Disjoint u (support p) := Finset.disjoint_left.mpr fun _ h =>
      Finset.mem_compl.mp (Finset.mem_erase.mp (sub h)).2
    have d : Disjoint (anchors p) u := (Disjoint.mono_right Finset.subset_union_left dis).symm
    have good : anchors p ∪ u ∈ seven p := by
      rw [sevenMem]
      refine ⟨?_,Finset.subset_union_left,?_⟩
      · rw [Finset.card_union_of_disjoint d,anchorCard,c]
      · intro eq
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
        apply Finset.disjoint_left.mp dis hz
        rw [←eq]
        exact Finset.mem_union_right _ hz
    exact (Finset.mem_union.mp (all _ good)).resolve_right
      (fun hx => (Finset.mem_erase.mp (sub hx)).1 rfl)

theorem sevenInjective : Function.Injective seven := by
  intro p q eq
  have a : anchors p = anchors q := by ext x; rw [common,common,eq]
  have s : support p = support q := by
    by_contra diff
    have m : support p ∈ seven q := by
      rw [sevenMem,←a]
      exact ⟨supportCard _,Finset.subset_union_left,diff⟩
    rw [←eq,sevenMem] at m
    exact m.2.2 rfl
  have b : tips p = tips q := by
    have split (p : Prefix 7) : tips p = support p \ anchors p := by
      ext x
      constructor
      · exact fun hx => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,away p hx⟩
      · intro hx
        obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp hs).resolve_left ha
    rw [split p,split q,s,a]
  exact prefixExt a b

theorem sevenMap {p q : Prefix 7} (e : Equiv.Perm (Fin 7))
    (ha : (anchors p).map e.toEmbedding = anchors q)
    (hb : (tips p).map e.toEmbedding = tips q) :
    (seven p).map e.finsetCongr.toEmbedding = seven q := by
  ext s
  obtain ⟨t,rfl⟩ := e.finsetCongr.surjective s
  change e.finsetCongr.toEmbedding t ∈ _ ↔ _
  rw [Finset.mem_map',sevenMem,sevenMem]
  change _ ↔ (t.map e.toEmbedding).card = 4 ∧ anchors q ⊆ t.map e.toEmbedding ∧
    t.map e.toEmbedding ≠ support q
  rw [support,support,←ha,←hb,←Finset.map_union,Finset.card_map,Finset.map_subset_map]
  simp

def ElevenModel (G : Families 11) : Prop :=
  ∃ p : Prefix 11, ∃ q : Prefix 7, G = make p (seven q)

theorem modelIso {G H : Families 11} (g : ElevenModel G) (h : ElevenModel H) : Iso G H := by
  obtain ⟨p,r,rfl⟩ := g
  obtain ⟨q,s,rfl⟩ := h
  obtain ⟨e,a,b,_⟩ := extendLabels r s (Equiv.refl _)
  exact (isoIff (n := 11) (by decide) p q _ _).mpr ⟨e,sevenMap e a b⟩

theorem modelClosed {G H : Families 11} (g : ElevenModel G) (h : Iso G H) : ElevenModel H := by
  obtain ⟨p,r,rfl⟩ := g
  obtain ⟨e,rfl⟩ := h
  obtain ⟨q,a,b⟩ := movePrefix p e
  obtain ⟨f,c⟩ := restrictLabels e a b
  obtain ⟨s,d,k⟩ := movePrefix r f
  refine ⟨q,s,?_⟩
  rw [mapLift _ e f a b c,sevenMap f d k]

theorem winnerIso {n : ℕ} {G H : Families n} (g : extremal G) (h : Iso G H) : extremal H := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨?_,pullback_deficient e.symm.toEmbedding ?_ g.2.1,?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hs
    exact (Finset.card_map _).trans (g.1 t ht)
  · intro s hs
    exact Finset.mem_map_equiv.mp hs
  · rw [Finset.card_map,g.2.2]

def ElevenSeed : Prop := ∃ G : Families 11, extremal G ∧ ElevenModel G

theorem modelCharacterization (seed : ElevenSeed) (unique11 : OneClass 11) (G : Families 11) :
    extremal G ↔ ElevenModel G := by
  obtain ⟨H,w,m⟩ := seed
  constructor
  · exact fun g => modelClosed m (unique11 ⟨H,w⟩ ⟨G,g⟩)
  · exact fun g => winnerIso w (modelIso m g)

theorem elevenCount (seed : ElevenSeed) (unique11 : OneClass 11) : count 11 = 415800 := by
  have h := modelCharacterization seed unique11
  let f : Prefix 11 × Prefix 7 → Winners 11 := fun z =>
    ⟨make z.1 (seven z.2),(h _).mpr ⟨z.1,z.2,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p,r⟩ ⟨q,s⟩ eq
      have parts := uniqueParts (n := 11) (by decide) (p := p) (q := q)
        (G := seven r) (H := seven s) (congrArg Subtype.val eq)
      exact Prod.ext parts.1 (sevenInjective parts.2)
    · rintro ⟨G,w⟩
      obtain ⟨p,q,rfl⟩ := (h G).mp w
      exact ⟨⟨p,q⟩,rfl⟩
  unfold count
  rw [← Fintype.card_congr (Equiv.ofBijective f bij),Fintype.card_prod,prefixCount,prefixCount]
  decide

#print axioms sevenInjective
#print axioms modelCharacterization
#print axioms elevenCount

end Paper7Threshold.Ordered
