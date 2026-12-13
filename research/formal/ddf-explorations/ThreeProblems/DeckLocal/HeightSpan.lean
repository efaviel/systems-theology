import DeckLocal.HeightClasses
import DeckLocal.HeightLines

/-! Ordered endpoint degrees turn the comparison table into a strict
upper triangle. Shorter spans can be removed before testing a longer span. -/

namespace DeckLocal.Height

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem two_slices {D : Type*} [DecidableEq D] (S : Finset D) (p q : D) (f : D → ℕ)
    (hp : p∈S) (hq : q∈S) (ord : f p<f q) :
    (S.filter (fun z => f z<f p)).card+(S.filter (fun z => f q<f z)).card+2 ≤ S.card := by
  let A := S.filter fun z => f z<f p
  let B := S.filter fun z => f q<f z
  have bad (z : D) (hz : z∈A∪B) : f z<f p ∨ f q<f z := by
    rcases mem_union.mp hz with ha|hb
    · exact Or.inl (mem_filter.mp (show z∈S.filter (fun x => f x<f p) from ha)).2
    · exact Or.inr (mem_filter.mp (show z∈S.filter (fun x => f q<f x) from hb)).2
  have pA : p∉A∪B := fun u => by rcases bad _ u with h|h <;> omega
  have qA : q∉A∪B := fun u => by rcases bad _ u with h|h <;> omega
  have pq : p≠q := fun h => (lt_irrefl _) (h ▸ ord)
  have dis : Disjoint A B := disjoint_left.mpr (fun z ha hb => by
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega)
  have h : insert p (insert q (A∪B)) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact hp
    rcases mem_insert.mp h with rfl|h
    · exact hq
    rcases mem_union.mp h with ha|hb
    · exact (mem_filter.mp ha).1
    · exact (mem_filter.mp hb).1
  have bound := card_le_card h
  rw [card_insert_of_notMem (by simp [pq,pA]),card_insert_of_notMem qA,card_union_of_disjoint dis] at bound
  exact bound

def WindowCertificate (S : Finset Degree) (score : Degree → ℕ) (k : ℕ) (t : Degree × Degree) : Prop :=
  ∃ d,d+2≤k ∧ ∃ F : Fin d → Cut,weight F t.1 t.2≠0 ∧
    ∀ a∈S,∀ b∈S,score a<score t.1 ∨ score t.2<score b → weight F a b=0

theorem no_three_window (S : Finset Degree) (score : Degree → ℕ) (k : ℕ) (p q : Degree)
    (hp : p∈S) (hq : q∈S) (ord : score p<score q) (gp : NoThreeCollinear S)
    (small : S.card+3≤2*k) : WindowCertificate S score k (p,q) := by
  let L := S.filter fun z => score z<score p
  let R := S.filter fun z => score q<score z
  obtain ⟨d,needed,F,nz,kill⟩ := cut_cover S L R p q hp hq (filter_subset _ _) (filter_subset _ _)
    (by simp [L]) (by simp [R]) gp
  have cost : L.card+R.card+2≤S.card := two_slices S p q score hp hq ord
  refine ⟨d,by omega,F,nz,?_⟩
  intro a ha b hb outside
  exact kill a b (outside.imp (fun h => mem_filter.mpr ⟨ha,h⟩) (fun h => mem_filter.mpr ⟨hb,h⟩))

theorem reconstruct_by_windows {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (constant : UniformClasses A.before) (S : Finset Degree) (score : Degree → ℕ)
    (keys : ∀ v∈unresolved A.before,(key A.before v).1∈S ∧ (key A.before v).2∈S)
    (separate : Set.InjOn score ↑S)
    (order : ∀ v∈unresolved A.before,score (key A.before v).1<score (key A.before v).2)
    (cert : ∀ v∈unresolved A.before,WindowCertificate S score k (key A.before v)) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨e,labels⟩ := match_labels profile
  let K := key A.before
  let span (v : Fin n × Fin n) := score (K v).2 - score (K v).1
  have all (m : ℕ) : ∀ v∈unresolved A.before,span v=m →
      (B.before (e v.1) (e v.2) ↔ A.before v.1 v.2) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v hv eqn
      let p := (K v).1
      let q := (K v).2
      obtain ⟨hp,hq⟩ := keys v hv
      have ord : score p<score q := order v hv
      obtain ⟨d,hd,F,nz,kill⟩ := cert v hv
      apply class_pair_iff_or_fixed A B e labels constant v hv F (mom d hd F) nz
      intro w hw different
      obtain ⟨ha,hb⟩ := keys w hw
      have wo : score (K w).1<score (K w).2 := order w hw
      by_cases left : score (K w).1<score p
      · exact Or.inl (kill _ ha _ hb (Or.inl left))
      by_cases right : score q<score (K w).2
      · exact Or.inl (kill _ ha _ hb (Or.inr right))
      have short : span w < m := by
        change score (K w).2 - score (K w).1 < m
        change score q-score p=m at eqn
        by_contra! long
        have lo : score (K w).1=score p := by omega
        have hi : score (K w).2=score q := by omega
        exact different (Prod.ext (separate ha hp lo) (separate hb hq hi))
      exact Or.inr (ih (span w) short w hw rfl)
  refine ⟨⟨e,fun {x y} => ?_⟩⟩
  by_cases inside : (x,y)∈unresolved A.before
  · exact all _ (x,y) inside rfl
  · exact known_iff A.irrefl A.trans B.irrefl B.trans e labels x y (fun h => inside ((mem_unresolved _).mpr h))

theorem reconstruct_by_span {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (constant : UniformClasses A.before) (S : Finset Degree) (score : Degree → ℕ)
    (keys : ∀ v∈unresolved A.before,(key A.before v).1∈S ∧ (key A.before v).2∈S)
    (separate : Set.InjOn score ↑S)
    (order : ∀ v∈unresolved A.before,score (key A.before v).1<score (key A.before v).2)
    (gp : NoThreeCollinear S) (small : S.card+3≤2*k) : Nonempty (A.before ≃r B.before) :=
  reconstruct_by_windows A B profile mom constant S score keys separate order
    (fun v hv => no_three_window S score k _ _ (keys v hv).1 (keys v hv).2 (order v hv) gp small)

#print axioms reconstruct_by_span

end DeckLocal.Height

