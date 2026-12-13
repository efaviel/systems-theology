import DeckLocal.EightAtSeventeenEvidence

/-! A cubic orbit statistic for small positive weight vectors. A finite
decoder only has to return an orbit representative for each statistic. -/

namespace DeckLocal.EightAtSeventeen.Cubic

open Finset MvPolynomial DeckLocal.RigidCore Evidence

def cubic (codes : List ℕ) (w : V → ℕ) : ℕ :=
  ∑ t : Fin codes.length, (∑ i : V, 2^i.val * w (digit (codes.get t) i))^3

def separateCodes (codes : List ℕ) : Bool :=
  decide (∀ i j : Fin codes.length, (∀ x : V, digit (codes.get i) x = digit (codes.get j) x) → i = j)

private noncomputable def listing {a : ℕ} {codes : List ℕ} (good : codes.all (valid a) = true)
    (full : fullCover a codes = true) (sep : separateCodes codes = true) : Fin codes.length ≃ (Rel a ≃r Rel a) := by
  let build := fun i : Fin codes.length => autoOf a (codes.get i) ((List.all_eq_true.mp good) _ (List.get_mem ..))
  apply Equiv.ofBijective build
  constructor
  · intro i j same
    exact of_decide_eq_true sep i j (fun x => congrArg (fun g : Rel a ≃r Rel a => g x) same)
  · intro g
    obtain ⟨p,hp,z⟩ := list_autos full g
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i,RelIso.ext (fun x => (z x).symm)⟩

theorem cubic_eq {a : ℕ} {codes : List ℕ} (good : codes.all (valid a) = true)
    (full : fullCover a codes = true) (sep : separateCodes codes = true)
    (w v : V → ℕ) (mom : HasMoments (fun (g : Rel a ≃r Rel a) i => g i) w v 3) :
    cubic codes w = cubic codes v := by
  classical
  let L := ∑ i : V, C (2^(i.val) : ℤ) * (X i : MvPolynomial V ℤ)
  have ld : L.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  have cube : (L^3).totalDegree ≤ 3 := (totalDegree_pow _ _).trans (by omega)
  have mom' := eval_moments _ _ _ _ mom (L^3) cube
  have eq (u : V → ℕ) :
      cubic codes u = ∑ g : Rel a ≃r Rel a, (∑ i : V, 2^i.val * u (g i))^3 := by
    exact Fintype.sum_equiv (listing good full sep) _ _ (fun _ => rfl)
  rw [eq,eq]
  exact_mod_cast (by simpa [L] using mom' :
    (∑ g : Rel a ≃r Rel a, (∑ i : V, (2:ℤ)^i.val * (w (g i) : ℤ))^3) =
    ∑ g : Rel a ≃r Rel a, (∑ i : V, (2:ℤ)^i.val * (v (g i) : ℤ))^3)

def compositions : ℕ → ℕ → List (List ℕ)
  | 0,t => if t = 0 then [[]] else []
  | n+1,t => (List.range (t+1)).flatMap fun h => (compositions n (t-h)).map ((h+1) :: ·)

theorem composition_member (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x) :
    xs ∈ compositions xs.length (xs.sum-xs.length) := by
  induction xs with
  | nil => simp [compositions]
  | cons h xs ih =>
    have pos := hp h (by simp)
    have posxs : ∀ x ∈ xs, 0 < x := fun x hx => hp x (by simp [hx])
    have floor : xs.length ≤ xs.sum := by
      simpa using (List.sum_le_sum (l := xs) (f := fun _ => 1) (g := id) (fun x hx => posxs x hx))
    simp only [List.length_cons,List.sum_cons,compositions]
    apply List.mem_flatMap.mpr
    refine ⟨h-1,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨xs,?_,by congr 1; omega⟩
    rw [show h+xs.sum-(xs.length+1)-(h-1) = xs.sum-xs.length by omega]
    exact ih posxs

def wordAt (xs : List ℕ) (i : V) := xs.getD i.val 0

theorem wordAt_ofFn (w : V → ℕ) (i : V) : wordAt (List.ofFn w) i = w i := by
  fin_cases i <;> rfl

def repAt (z : ℕ) (i : V) := (z >>> (4*i.val)) % 16

def agrees (codes : List ℕ) (decode : ℕ → ℕ) (xs : List ℕ) : Bool :=
  let w := wordAt xs
  let z := decode (cubic codes w)
  codes.any fun p => (List.finRange 8).all fun i => w (digit p i) == repAt z i

theorem aligns {a : ℕ} {codes : List ℕ} (good : codes.all (valid a) = true)
    (decode : ℕ → ℕ) (checked : (compositions 8 7).all (agrees codes decode) = true)
    (w v : V → ℕ) (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i)
    (ws : (∑ i, w i) = 15) (vs : (∑ i, v i) = 15) (same : cubic codes w = cubic codes v) :
    ∃ g : Rel a ≃r Rel a, ∀ i, w i = v (g i) := by
  classical
  have represents (u : V → ℕ) (pos : ∀ i, 0 < u i) (total : (∑ i, u i) = 15) :
      ∃ g : Rel a ≃r Rel a, ∀ i, u (g i) = repAt (decode (cubic codes u)) i := by
    let xs := List.ofFn u
    have inC := composition_member xs (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact pos i)
    have len : xs.length = 8 := List.length_ofFn
    have sum : xs.sum = 15 := by simpa only [xs,Fin.sum_ofFn] using total
    rw [sum,len] at inC
    obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ((List.all_eq_true.mp checked) _ inC)
    refine ⟨autoOf a p ((List.all_eq_true.mp good) _ hp),?_⟩
    have hw : wordAt xs = u := funext (wordAt_ofFn u)
    intro i
    have h := eq_of_beq (List.all_eq_true.mp e i (List.mem_finRange i))
    change wordAt xs (digit p i) = repAt (decode (cubic codes (wordAt xs))) i at h
    change u (digit p i) = _
    simpa only [hw] using h
  obtain ⟨g,hg⟩ := represents w wp ws
  obtain ⟨h,hh⟩ := represents v vp vs
  refine ⟨g.symm.trans h,fun i => ?_⟩
  have s := (hg (g.symm i)).trans ((congrArg (fun t => repAt (decode t) (g.symm i)) same).trans (hh _).symm)
  change w i = v (h (g.symm i))
  simpa only [g.apply_symm_apply] using s

#print axioms cubic_eq
#print axioms aligns

end DeckLocal.EightAtSeventeen.Cubic
