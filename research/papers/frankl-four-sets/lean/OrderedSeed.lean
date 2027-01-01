import OrderedEleven
import OrderedSize

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open PaperSeven.Lifting
open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def outer : Prefix 11 :=
  ⟨⟨{0,1},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide +kernel⟩⟩,
   ⟨{2,3},Finset.mem_powersetCard.mpr ⟨by decide +kernel,by decide +kernel⟩⟩⟩

def inner : Prefix 7 :=
  ⟨⟨{0,1},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide +kernel⟩⟩,
   ⟨{5,6},Finset.mem_powersetCard.mpr ⟨by decide +kernel,by decide +kernel⟩⟩⟩

def seedBlocks : Families 7 := blocks 7 [15,23,27,39,43,71,75,51,83]

def shift : Fin 7 ↪ Fin 11 where
  toFun i := ⟨i.val+4,by omega⟩
  inj' := by
    intro i j eq
    have val := congrArg Fin.val eq
    exact Fin.ext (Nat.add_right_cancel val)

def shiftSet : Ground 7 ↪ Ground 11 :=
  ⟨Finset.map shift,Finset.map_injective shift⟩

theorem sevenShape : seven inner = seedBlocks := by decide +kernel

theorem seedShape : prependFour seedBlocks =
    front outer ∪ seedBlocks.map shiftSet := by
  rw [allArms]
  decide +kernel

theorem oldBijection : ∃ f : Equiv.Perm (Fin 7), ∀ i, shift i = tailLabel outer (f i) := by
  have out : ∀ i, shift i ∈ (support outer)ᶜ := by decide +kernel
  let g : Fin 7 ≃ ↥((support outer)ᶜ) := Equiv.ofBijective
    (fun i => ⟨shift i,out i⟩) (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun _ _ eq => shift.injective (congrArg Subtype.val eq),
         by rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin,supportCard]⟩)
  refine ⟨g.trans (tailEquiv outer).symm,?_⟩
  intro i
  change shift i = (tailEquiv outer ((tailEquiv outer).symm (g i))).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem realize : ElevenModel (prependFour seedBlocks) := by
  obtain ⟨f,h⟩ := oldBijection
  obtain ⟨q,a,b⟩ := movePrefix inner f
  refine ⟨outer,q,?_⟩
  rw [seedShape,make,←sevenMap f a b,sevenShape]
  congr 1
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro s
  change s.map shift = (s.map f.toEmbedding).map (tailLabel outer)
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext h

theorem separator : HasStrictSeparator seedBlocks := by
  let basis (i : Fin 7) := seedBlocks.filter (i ∈ ·)
  refine ⟨7,fun i => pointTest i (basis i),costs [1141,1141,257,257,257,154,154],
    fun i => pointTest_stable _ _ _ ?_,?_⟩
  · intro g hg gi
    exact ⟨g,Finset.mem_filter.mpr ⟨hg,gi⟩,le_rfl⟩
  · decide +kernel

theorem actualSeed (threshold11 : fcFour 11 = 25) : ElevenSeed := by
  obtain ⟨u,size,_⟩ := frankl_nonFC4_prepend_four_recurrence seedBlocks
    (by unfold FourUniform; decide +kernel)
    (by decide +kernel : seedBlocks.card = 9)
    ((poonen_nonFC_iff_strict_separator _).mpr separator)
  have extn := prepend_four_preserves_deficient_extension
    ((deficient_extension_iff_strict_separator _).mpr separator)
  exact ⟨_,⟨u,extn,by rw [size,threshold11]⟩,realize⟩

theorem count11 (threshold11 : fcFour 11 = 25) (unique11 : OneClass 11) :
    count 11 = 415800 := elevenCount (actualSeed threshold11) unique11

theorem allThreeCounts (threshold11 : fcFour 11 = 25) (unique11 : OneClass 11)
    (classified : AtOrders) (k : ℕ) :
    96 * 4^k * count (11+4*k) = (11+4*k).factorial := by
  have h := (chain classified (b := 11) (Or.inl rfl) k).2.2
  rw [count11 threshold11 unique11,show Nat.factorial 11 = 96 * 415800 by decide] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 415800)
  calc
    _ = 4^k * (96 * 415800) * count (11+4*k) := by ring
    _ = _ := by rw [h]; ring

theorem examples (threshold11 : fcFour 11 = 25) (unique11 : OneClass 11)
    (classified : AtOrders) :
    count 11 = 415800 ∧ count 15 = 3405402000 ∧
    count 19 = 79196028912000 ∧ count 23 = 4207685016094560000 := by
  have h := allThreeCounts threshold11 unique11 classified
  have a := h 1
  have b := h 2
  have c := h 3
  norm_num [Nat.factorial] at a b c
  exact ⟨count11 threshold11 unique11,by omega,by omega,by omega⟩

#print axioms sevenShape
#print axioms seedShape
#print axioms separator
#print axioms actualSeed
#print axioms count11
#print axioms allThreeCounts
#print axioms examples

end Paper7Threshold.Ordered
