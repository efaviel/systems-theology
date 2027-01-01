import Paper7Deletion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
Counting labelled ordered lifts. Extremality is defined on the actual DDF
families. Classification is an explicit hypothesis only in the last section.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 1500000

abbrev Ground (n : ℕ) := Finset (Fin n)
abbrev Families (n : ℕ) := Family (Fin n)
abbrev Pairs {n : ℕ} (s : Ground n) := ↥(s.powersetCard 2)
abbrev Prefix (n : ℕ) := Σ a : Pairs (Finset.univ : Ground n), Pairs (a.valᶜ)

variable {n : ℕ}

def anchors (p : Prefix n) := p.1.val
def tips (p : Prefix n) := p.2.val
def support (p : Prefix n) := anchors p ∪ tips p

theorem anchorCard (p : Prefix n) : (anchors p).card = 2 :=
  (Finset.mem_powersetCard.mp p.1.property).2

theorem tipCard (p : Prefix n) : (tips p).card = 2 :=
  (Finset.mem_powersetCard.mp p.2.property).2

theorem away (p : Prefix n) {b : Fin n} (hb : b ∈ tips p) : b ∉ anchors p :=
  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp p.2.property).1 hb)

theorem supportCard (p : Prefix n) : (support p).card = 4 := by
  have dis : Disjoint (anchors p) (tips p) :=
    Finset.disjoint_left.mpr fun _ ha hb => away p hb ha
  rw [support,Finset.card_union_of_disjoint dis,anchorCard,tipCard]

theorem prefixExt {p q : Prefix n} (a : anchors p = anchors q) (b : tips p = tips q) :
    p = q := by
  rcases p with ⟨p,bp⟩
  rcases q with ⟨q,bq⟩
  have ep : p = q := Subtype.ext a
  subst q
  have eb : bp = bq := Subtype.ext b
  rw [eb]

theorem prefixCount (n : ℕ) :
    Fintype.card (Prefix n) = n.choose 2 * (n-2).choose 2 := by
  rw [Fintype.card_sigma]
  have eq (a : Pairs (Finset.univ : Ground n)) :
      Fintype.card (Pairs (a.valᶜ)) = (n-2).choose 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin,(Finset.mem_powersetCard.mp a.property).2]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

def tailEquiv (p : Prefix n) : Fin (n-4) ≃ ↥((support p)ᶜ) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,supportCard])).symm

def tailLabel (p : Prefix n) : Fin (n-4) ↪ Fin n where
  toFun x := (tailEquiv p x).val
  inj' := fun _ _ h => (tailEquiv p).injective (Subtype.ext h)

def tailSet (p : Prefix n) : Ground (n-4) ↪ Ground n :=
  ⟨Finset.map (tailLabel p), Finset.map_injective (tailLabel p)⟩

def crossing (p : Prefix n) (s : Ground n) : Prop :=
  s.card = 4 ∧ anchors p ⊆ s ∧ ∃ b ∈ tips p, b ∈ s

def front (p : Prefix n) : Families n :=
  Finset.univ.filter (crossing p)

def make (p : Prefix n) (H : Families (n-4)) : Families n :=
  front p ∪ H.map (tailSet p)

theorem frontMem {p : Prefix n} {s : Ground n} : s ∈ front p ↔ crossing p s := by
  simp [front]

theorem tailAway (p : Prefix n) (s : Ground (n-4)) :
    Disjoint (tailSet p s) (support p) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_compl.mp (tailEquiv p i).property

theorem recoverTail (p : Prefix n) (H : Families (n-4)) :
    (make p H).filter (fun s => Disjoint s (support p)) = H.map (tailSet p) := by
  ext s
  simp only [Finset.mem_filter,make,Finset.mem_union,frontMem]
  constructor
  · rintro ⟨h|h,d⟩
    · obtain ⟨b,hb,hs⟩ := h.2.2
      exact (Finset.disjoint_left.mp d hs (Finset.mem_union_right _ hb)).elim
    · exact h
  · intro h
    refine ⟨Or.inr h,?_⟩
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp h
    exact tailAway p s

theorem onPrefix {p : Prefix n} {s : Ground n} {H : Families (n-4)}
    (hs : s ∈ make p H) (hit : ¬Disjoint s (support p)) : crossing p s := by
  rcases Finset.mem_union.mp hs with hf | ht
  · exact frontMem.mp hf
  · obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp ht
    exact (hit (tailAway p s)).elim

/-- A triple with all possible extensions present. -/
def full (G : Families n) (t : Ground n) : Prop :=
  t.card = 3 ∧ ∀ x, x ∉ t → insert x t ∈ G

theorem cores {p : Prefix n} {H : Families (n-4)} {t : Ground n} (hn : 8 ≤ n) :
    full (make p H) t ↔ ∃ b ∈ tips p, t = insert b (anchors p) := by
  constructor
  · rintro ⟨ct,all⟩
    have touches : ¬Disjoint t (support p) := by
      intro d
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (anchors p).card by rw [anchorCard]; decide)
      have hac : a ∈ support p := Finset.mem_union_left _ ha
      have m := all a (fun h => Finset.disjoint_left.mp d h hac)
      have f := onPrefix m (fun z => Finset.disjoint_left.mp z (Finset.mem_insert_self _ _) hac)
      obtain ⟨b,hb,h⟩ := f.2.2
      rcases Finset.mem_insert.mp h with rfl|h
      · exact away p hb ha
      · exact Finset.disjoint_left.mp d h (Finset.mem_union_right _ hb)
    have fresh : ∃ x, x ∉ t ∪ support p := by
      by_contra! no
      have sub : Finset.univ ⊆ t ∪ support p := fun x _ => no x
      have low := Finset.card_le_card sub
      have high := Finset.card_union_le t (support p)
      rw [Finset.card_univ,Fintype.card_fin] at low
      rw [ct,supportCard] at high
      omega
    obtain ⟨x,hx⟩ := fresh
    have nt : x ∉ t := fun h => hx (Finset.mem_union_left _ h)
    have ns : x ∉ support p := fun h => hx (Finset.mem_union_right _ h)
    have f := onPrefix (all x nt) (fun d => touches (Disjoint.mono_left (Finset.subset_insert _ _) d))
    have sub : anchors p ⊆ t := by
      intro a ha
      rcases Finset.mem_insert.mp (f.2.1 ha) with rfl|h
      · exact (ns (Finset.mem_union_left _ ha)).elim
      · exact h
    obtain ⟨b,hb,h⟩ := f.2.2
    have bt : b ∈ t := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact (ns (Finset.mem_union_right _ hb)).elim
      · exact h
    refine ⟨b,hb,(Finset.eq_of_subset_of_card_le (Finset.insert_subset bt sub) ?_).symm⟩
    rw [Finset.card_insert_of_notMem (away p hb),anchorCard,ct]
  · rintro ⟨b,hb,rfl⟩
    have card : (insert b (anchors p)).card = 3 := by
      rw [Finset.card_insert_of_notMem (away p hb),anchorCard]
    refine ⟨card,?_⟩
    intro x hx
    apply Finset.mem_union_left
    apply frontMem.mpr
    exact ⟨by rw [Finset.card_insert_of_notMem hx,card],
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
      b,hb,by simp⟩

theorem recoverAnchors {p : Prefix n} {H : Families (n-4)} (hn : 8 ≤ n) (a : Fin n) :
    a ∈ anchors p ↔ ∀ t, full (make p H) t → a ∈ t := by
  constructor
  · intro ha t ht
    obtain ⟨b,_,rfl⟩ := (cores hn).mp ht
    exact Finset.mem_insert_of_mem ha
  · intro h
    have other : ∃ b ∈ tips p, b ≠ a := by
      by_contra! only
      have sub : tips p ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (only b hb)
      have := Finset.card_le_card sub
      rw [tipCard,Finset.card_singleton] at this
      omega
    obtain ⟨b,hb,ne⟩ := other
    exact (Finset.mem_insert.mp (h _ ((cores hn).mpr ⟨b,hb,rfl⟩))).resolve_left ne.symm

theorem recoverTips {p : Prefix n} {H : Families (n-4)} (hn : 8 ≤ n) (b : Fin n) :
    b ∈ tips p ↔ b ∉ anchors p ∧ ∃ t, full (make p H) t ∧ b ∈ t := by
  constructor
  · intro hb
    exact ⟨away p hb, _, (cores hn).mpr ⟨b,hb,rfl⟩, Finset.mem_insert_self _ _⟩
  · rintro ⟨ha,t,ht,hb⟩
    obtain ⟨c,hc,rfl⟩ := (cores hn).mp ht
    rwa [(Finset.mem_insert.mp hb).resolve_right ha]

theorem uniqueParts (hn : 8 ≤ n) {p q : Prefix n} {G H : Families (n-4)}
    (e : make p G = make q H) : p = q ∧ G = H := by
  have a : anchors p = anchors q := by
    ext x
    rw [recoverAnchors (H := G) hn,recoverAnchors (H := H) hn,e]
  have b : tips p = tips q := by
    ext x
    rw [recoverTips (H := G) hn,recoverTips (H := H) hn,e,a]
  have ep := prefixExt a b
  subst q
  refine ⟨rfl, Finset.map_injective (tailSet p) ?_⟩
  rw [← recoverTail, ← recoverTail, e]

def extremal (G : Families n) : Prop :=
  FourUniform G ∧ HasDeficientExtension G ∧ G.card + 1 = fcFour n

abbrev Winners (n : ℕ) := {G : Families n // extremal G}
def count (n : ℕ) := Fintype.card (Winners n)

/-- Exact structural input at a single order. -/
def Classified (n : ℕ) : Prop :=
  ∀ G : Families n, extremal G ↔
    ∃ p : Prefix n, ∃ H : Families (n-4), extremal H ∧ G = make p H

def StepOrders (n : ℕ) : Prop := n = 15 ∨ n = 17 ∨ 18 ≤ n

def classificationEquiv (hn : 8 ≤ n) (h : Classified n) :
    Prefix n × Winners (n-4) ≃ Winners n :=
  Equiv.ofBijective
    (fun z => ⟨make z.1 z.2.val,(h _).mpr ⟨z.1,_,z.2.property,rfl⟩⟩) (by
      constructor
      · rintro ⟨p,G⟩ ⟨q,H⟩ eq
        have parts := uniqueParts hn (p := p) (q := q) (G := G.val) (H := H.val)
          (congrArg Subtype.val eq)
        exact Prod.ext parts.1 (Subtype.ext parts.2)
      · rintro ⟨G,win⟩
        obtain ⟨p,H,hw,rfl⟩ := (h G).mp win
        exact ⟨⟨p,⟨H,hw⟩⟩,rfl⟩)

theorem labelled (hn : 8 ≤ n) (h : Classified n) :
    count n = n.choose 2 * (n-2).choose 2 * count (n-4) := by
  unfold count
  rw [← Fintype.card_congr (classificationEquiv hn h), Fintype.card_prod, prefixCount]

theorem factorial (hn : 8 ≤ n) (h : Classified n) :
    4 * (n-4).factorial * count n = n.factorial * count (n-4) := by
  have one := Nat.choose_mul_factorial_mul_factorial (n := n) (k := 2) (by omega)
  have two := Nat.choose_mul_factorial_mul_factorial (n := n-2) (k := 2) (by omega)
  rw [show n-2-2=n-4 by omega] at two
  rw [← two] at one
  rw [labelled hn h,← one,show Nat.factorial 2 = 2 by decide]
  ring

#print axioms prefixCount
#print axioms cores
#print axioms uniqueParts
#print axioms labelled
#print axioms factorial

end Paper7Threshold.Ordered
