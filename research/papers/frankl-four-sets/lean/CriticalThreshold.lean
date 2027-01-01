import UniversalThreshold

/-!
The exact-size version of the density criterion is necessary and sufficient.
A least failing order forces the complete incident profile on a family of
exactly the predicted size. Its proper restrictions are all strictly smaller
than their respective predicted thresholds.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Paper7.Transfer
open Paper7Threshold.Deletion

namespace Paper7Threshold.Universal

set_option maxHeartbeats 2000000

def Profile {n : ℕ} (G : Family (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), 0 < A.card → 5 ≤ n-A.card →
    formula n + 1 ≤ formula (n-A.card) + touches G A

def Sparse {n : ℕ} (G : Family (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), 5 ≤ S.card → S.card < n →
    (G.filter fun g => g ⊆ S).card < formula S.card

def CriticalFC (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ G : Family (Fin n), FourUniform G → G.card = formula n →
    Sparse G → ¬ HasDeficientExtension G

private theorem boundAt {n : ℕ} (hn : 5 ≤ n) :
    excess n ≤ targetE n ↔ fcFour n ≤ formula n := by
  have sq : n^2 = n*(n-3) + 3*n := by
    calc
      _ = n*(n-3+3) := by rw [Nat.sub_add_cancel (show 3 ≤ n by omega),pow_two]
      _ = _ := by ring
  have eq := offset_eq n
  rw [signed_offset]
  unfold formula targetE
  split_ifs <;> omega

theorem profile_sparse {n : ℕ} {G : Family (Fin n)} (size : G.card = formula n)
    (p : Profile G) : Sparse G := by
  intro S lo hi
  have c : n-Sᶜ.card = S.card := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  have f := p Sᶜ (by rw [Finset.card_compl]; simp only [Fintype.card_fin]; omega) (by omega)
  rw [c] at f
  have sub : (G.filter fun g => g ⊆ S) ⊆ (G.filter fun g => Disjoint g Sᶜ) := by
    intro g hg
    obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨mem,Finset.disjoint_left.mpr fun _ hx hc =>
      (Finset.mem_compl.mp hc) (inside hx)⟩
  have count := Finset.card_le_card sub
  have split := G.card_filter_add_card_filter_not (fun g => Disjoint g Sᶜ)
  unfold touches at f
  omega

theorem sparse_profile {n : ℕ} {G : Family (Fin n)} (size : G.card = formula n)
    (s : Sparse G) : Profile G := by
  intro A pos live
  have c : Aᶜ.card = n-A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have f := s Aᶜ (by omega) (by omega)
  rw [c] at f
  have sub : (G.filter fun g => Disjoint g A) ⊆ (G.filter fun g => g ⊆ Aᶜ) := by
    intro g hg
    obtain ⟨mem,away⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨mem,fun _ hx =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp away hx)⟩
  have count := Finset.card_le_card sub
  have split := G.card_filter_add_card_filter_not (fun g => Disjoint g A)
  unfold touches
  omega

theorem leastWitness {n : ℕ} (hn : 5 ≤ n)
    (prior : ∀ t < n, excess t ≤ targetE t) (bad : ¬excess n ≤ targetE n) :
    ∃ G : Family (Fin n), FourUniform G ∧ G.card = formula n ∧ Profile G ∧
      Sparse G ∧ HasDeficientExtension G := by
  obtain ⟨H,uniform,extn,big⟩ := maximum n
  have le : formula n ≤ H.card := by rw [boundAt hn] at bad; omega
  obtain ⟨G,sub,size⟩ := Finset.exists_subset_card_eq le
  have hu : FourUniform G := fun g hg => uniform g (sub hg)
  have hx : HasDeficientExtension G := by
    obtain ⟨T,ft,dt,B,cover,closed,rare⟩ := extn
    exact ⟨T,ft,dt,B,fun g hg => cover g (sub hg),closed,rare⟩
  have p : Profile G := by
    intro A pos lo
    have small := (boundAt lo).mp (prior (n-A.card) (by omega))
    have counted := restriction hu hx A
    omega
  exact ⟨G,hu,size,p,profile_sparse size p,hx⟩

theorem criticalPropagation {N : ℕ} (hn : 5 ≤ N) (fc : CriticalFC N)
    (early : ∀ t < N, excess t ≤ targetE t) : ∀ n, excess n ≤ targetE n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < N
    · exact early n h
    by_contra bad
    obtain ⟨G,u,size,_,s,x⟩ := leastWitness (by omega) ih bad
    exact fc n (by omega) G u size s x

theorem criticalNecessary {N : ℕ} (hn : 5 ≤ N) (p : Proposed) : CriticalFC N := by
  intro n h G u size _
  have eq := (fromProposed p).exactCount n (by omega)
  exact (fc_four_forcing_threshold n (fcFour n)).mp le_rfl G u (by omega)

theorem critical14 : Proposed ↔
    (fcFour 10 + fcFour 11 + fcFour 12 + fcFour 13 ≤ 109) ∧ CriticalFC 14 := by
  constructor
  · intro p
    exact ⟨p.cofinal.all 10,criticalNecessary (by decide) p⟩
  rintro ⟨sum,fc⟩
  exact (FourSetBridge.fourValueTest (by decide : 8 ≤ 13)
    (fun h => criticalPropagation (by decide) fc (fun t ht => h t (by omega)))).mpr sum

theorem critical5 : Proposed ↔ CriticalFC 5 := by
  constructor
  · exact criticalNecessary (by decide)
  intro fc
  have all := criticalPropagation (by decide) fc (by
    intro t ht
    have small := pre_five t ht
    rw [signed_offset]
    unfold targetE
    omega)
  apply critical14.mpr
  refine ⟨?_,fun n hn => fc n (by omega)⟩
  have a := (boundAt (by decide : 5 ≤ 10)).mp (all 10)
  have b := (boundAt (by decide : 5 ≤ 11)).mp (all 11)
  have c := (boundAt (by decide : 5 ≤ 12)).mp (all 12)
  have d := (boundAt (by decide : 5 ≤ 13)).mp (all 13)
  norm_num [formula] at a b c d
  omega

private theorem difference {n a b : ℕ} (hn : 13 ≤ n) (h : Cheap n a b) :
    formula (n-a) + b ≤ formula n := by
  have positive : a ≤ n ∧ 3 ≤ n-a := by unfold Cheap at h; omega
  have sq (t : ℕ) (ht : 3 ≤ t) : t^2 = t*(t-3) + 3*t := by
    calc
      _ = t*(t-3+3) := by rw [Nat.sub_add_cancel ht,pow_two]
      _ = _ := by ring
  have hi := sq n (by omega)
  have lo := sq (n-a) positive.2
  have gap : n^2 = (n-a)^2 + 2*a*(n-a) + a^2 := by
    calc
      _ = (n-a+a)^2 := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel positive.1).symm
      _ = _ := by ring
  let num (t : ℕ) := t*(t-3) + (if t%4 = 0 then 8 else if t%4 = 3 then 12 else 10)
  suffices eq : num (n-a) + 4*b ≤ num n by
    change num (n-a)/4 + b ≤ num n/4
    omega
  unfold num
  rcases h with ⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩ <;> split_ifs <;> omega

theorem profileDense {n : ℕ} (hn : 13 ≤ n) {G : Family (Fin n)} (p : Profile G) :
    Meets G 1 7 ∧ Meets G 2 (n-2) ∧ Meets G 3 (n+3) ∧ Meets G 4 (2*n-6) ∧
    Meets G 5 (2*n-2) := by
  have no (A : Finset (Fin n)) (cheap : Cheap n A.card (touches G A)) : False := by
    have d := difference hn cheap
    unfold Cheap at cheap
    have := p A (by omega) (by omega)
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    intro A ha
    by_contra bad
    exact no A (by unfold Cheap; omega)

theorem criticalOfUniform5 (fc : UniformFC5) : CriticalFC 14 := by
  intro n hn G u size sparse
  obtain ⟨h1,h2,h3,h4,h5⟩ := profileDense (by omega) (sparse_profile size sparse)
  exact fc n hn G u h1 h2 h3 h4 h5

def UniformFC13 : Prop :=
  ∀ n ≥ 13, ∀ G : Family (Fin n), FourUniform G →
    Meets G 1 7 → Meets G 2 (n-2) → Meets G 3 (n+3) → Meets G 4 (2*n-6) →
    ¬ HasDeficientExtension G

theorem critical13 : Proposed ↔
    (fcFour 9 + fcFour 10 + fcFour 11 + fcFour 12 ≤ 90) ∧ CriticalFC 13 := by
  constructor
  · intro p
    exact ⟨p.cofinal.all 9,criticalNecessary (by decide) p⟩
  rintro ⟨sum,fc⟩
  exact (FourSetBridge.fourValueTest (by decide : 8 ≤ 12)
    (fun h => criticalPropagation (by decide) fc (fun t ht => h t (by omega)))).mpr sum

theorem criterion13 (fc : UniformFC13)
    (sum : fcFour 9 + fcFour 10 + fcFour 11 + fcFour 12 ≤ 90) : Conclusion := by
  refine fromProposed (critical13.mpr ⟨sum,?_⟩)
  intro n hn G u size sparse
  obtain ⟨h1,h2,h3,h4,_⟩ := profileDense hn (sparse_profile size sparse)
  exact fc n hn G u h1 h2 h3 h4

theorem seeds13 (fc : UniformFC13) (a : fcFour 9 ≤ 16) (b : fcFour 10 ≤ 20)
    (c : fcFour 11 ≤ 25) (d : fcFour 12 ≤ 29) : Conclusion :=
  criterion13 fc (by omega)

#print axioms profileDense
#print axioms criticalOfUniform5
#print axioms critical13
#print axioms criterion13
#print axioms seeds13
#print axioms profile_sparse
#print axioms sparse_profile
#print axioms leastWitness
#print axioms critical14
#print axioms critical5

end Paper7Threshold.Universal
