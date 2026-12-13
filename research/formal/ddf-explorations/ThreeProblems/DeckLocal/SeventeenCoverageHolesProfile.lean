import DeckLocal.SeventeenCoverageHoles

/-! At six vertices on each flank, degree eight recognizes the fully
connected flank vertices. The counts distinguish a single repeated hole
and align the peripheral edges when both hole pairs coincide. -/

namespace DeckLocal.SeventeenCoverage.Holes

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

abbrev Side := Fin 6

def rows (L : Bool → Side) (E : Side → Side → Prop) : Finset Side :=
  univ.filter fun x => (∀ b,x≠L b) ∧ ∀ y,E x y

private theorem card_indicator {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (univ.filter p).card=∑ x,if p x then (1:ℕ) else 0 := by rw [sum_boole,Nat.cast_id]

private def flag (p : Prop) : ℕ := if p then 1 else 0

private theorem card_flag {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (univ.filter p).card=∑ x,flag (p x) := by
  rw [card_indicator]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [flag,h]

private theorem flag_false : flag False=0 := by simp [flag]

private theorem outLow (L R : Bool → Side) (E : Side → Side → Prop) (x : Side) :
    outDeg (shape L R E) (low x)=(univ.filter (fun b => x≠L b)).card+(univ.filter (E x)).card := by
  rw [outDeg,card_flag,card_flag (fun b => x≠L b),card_flag (E x)]
  simp only [Fintype.sum_sum_type,shape,flag_false,sum_const_zero,zero_add]

private theorem outMid (L R : Bool → Side) (E : Side → Side → Prop) (b : Bool) :
    outDeg (shape L R E) (mid b)≤6 := by
  calc
    _ = (univ.filter (fun y => y≠R b)).card := by
      rw [outDeg,card_flag,card_flag (fun y => y≠R b)]
      simp only [Fintype.sum_sum_type,shape,flag_false,sum_const_zero,zero_add]
    _ ≤ 6 := by simpa using card_le_univ (univ.filter (fun y => y≠R b))

private theorem outTop (L R : Bool → Side) (E : Side → Side → Prop) (x : Side) :
    outDeg (shape L R E) (top x)=0 := by rw [outDeg,card_indicator]; simp [shape]

private theorem card_max (L R : Bool → Side) (E : Side → Side → Prop) :
    (univ.filter (fun x => outDeg (shape L R E) x=8)).card=(rows L E).card := by
  have atLow (x : Side) : outDeg (shape L R E) (low x)=8 ↔ (∀ b,x≠L b) ∧ ∀ y,E x y := by
    rw [outLow]
    have bs : (univ.filter (fun b => x≠L b)).card≤2 := by simpa using card_le_univ (univ.filter (fun b => x≠L b))
    have ys : (univ.filter (E x)).card≤6 := by simpa using card_le_univ (univ.filter (E x))
    have ef : (univ.filter (fun b => x≠L b)).card=2 ↔ ∀ b,x≠L b := by
      simpa using (card_filter_eq_iff (s:=(univ : Finset Bool)) (p:=fun b => x≠L b))
    have eg : (univ.filter (E x)).card=6 ↔ ∀ y,E x y := by
      simpa using (card_filter_eq_iff (s:=(univ : Finset Side)) (p:=E x))
    rw [←ef,←eg]
    omega
  have atMid (b : Bool) : outDeg (shape L R E) (mid b)≠8 := by have := outMid L R E b; omega
  rw [card_indicator,rows,card_indicator]
  simp only [Fintype.sum_sum_type,atLow,atMid,outTop,Nat.reduceEqDiff,ite_false,sum_const_zero,add_zero]

private def transpose (L R : Bool → Side) (E : Side → Side → Prop) :
    shape L R E ≃r flipRel (shape R L (fun x y => E y x)) where
  toFun
    | .inl x => top x
    | .inr (.inl b) => mid b
    | .inr (.inr y) => low y
  invFun
    | .inl x => top x
    | .inr (.inl b) => mid b
    | .inr (.inr y) => low y
  left_inv x := by rcases x with x|b|y <;> rfl
  right_inv x := by rcases x with x|b|y <;> rfl
  map_rel_iff' := by rintro (x|b|y) (z|c|w) <;> rfl

private theorem equal_rows {L R : Bool → Side} {E : Side → Side → Prop}
    (symmetric : degreeProfile (shape L R E)=degreeProfile (flipRel (shape L R E))) :
    (rows L E).card=(rows R (fun x y => E y x)).card := by
  let p := shape L R E
  let q := shape R L (fun x y => E y x)
  have profiles : degreeProfile p=degreeProfile q :=
    symmetric.trans (degreeProfile_congr (relIsoFlip (transpose L R E)))
  obtain ⟨e,eq⟩ := DeckLocal.Separation.degree_alignment _ _ profiles
  let b := e.subtypeEquiv (p:=fun x => outDeg p x=8) (q:=fun y => outDeg q y=8) (fun x => by rw [(eq x).1])
  have sz := Fintype.card_congr b
  simpa only [Fintype.card_subtype,p,q,card_max] using sz

private theorem repeated {L R : Bool → Side} {E : Side → Side → Prop}
    (l : L true=L false) (r : Function.Injective R) (force : Forced L R E) :
    (rows R (fun x y => E y x)).card<(rows L E).card := by
  have lc (b : Bool) : L b=L false := by cases b <;> simp [l]
  have diff : R false≠R true := fun h => Bool.false_ne_true (r h)
  have ls : rows L E=univ.erase (L false) := by
    ext x
    simp only [rows,mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · exact fun h => h.1 false
    · intro h
      refine ⟨fun b => by simpa only [lc] using h,fun y => ?_⟩
      by_cases eq : y=R false
      · exact force x y true (by simpa only [lc] using h) (fun bad => diff (eq.symm.trans bad))
      · exact force x y false h eq
  have rs : rows R (fun x y => E y x)⊆({R false,R true}ᶜ : Finset Side) := by
    intro y hy
    have h := (mem_filter.mp hy).2.1
    simpa using And.intro (h false) (h true)
  have h := card_le_card rs
  rw [ls]
  simpa [card_compl,diff,card_erase_of_mem] using (show (rows R (fun x y => E y x)).card<4+1 from
    Nat.lt_succ_of_le (by simpa [card_compl,diff] using h))

private theorem marked_perm {a b : Side} (U W : Finset Side) (ua : a∉U) (wb : b∉W) (sz : U.card=W.card) :
    ∃ e : Equiv.Perm Side,e a=b ∧ ∀ x,x∈U ↔ e x∈W := by
  let j : U ≃ W := Fintype.equivOfCardEq (by simpa using sz)
  let h := j.extendSubtype
  have off : h a∉W := j.extendSubtype_not_mem a ua
  let swap := Equiv.swap (h a) b
  have ok (y : Side) : swap y∈W ↔ y∈W := by
    by_cases first : y=h a
    · simp [swap,first,off,wb]
    by_cases second : y=b
    · simp [swap,second,off,wb]
    · rw [show swap y=y from Equiv.swap_apply_of_ne_of_ne first second]
  refine ⟨h.trans swap,by simp [swap],fun x => ?_⟩
  change x∈U ↔ swap (h x)∈W
  rw [ok]
  exact ⟨j.extendSubtype_mem x,fun yes => by_contra fun no => j.extendSubtype_not_mem x no yes⟩

private theorem both_repeat {L R : Bool → Side} {E : Side → Side → Prop}
    (l : L true=L false) (r : R true=R false) (force : Forced L R E)
    (sz : (rows L E).card=(rows R (fun x y => E y x)).card) :
    Nonempty (shape L R E ≃r flipRel (shape L R E)) := by
  let a := L false
  let b := R false
  have lc (i : Bool) : L i=a := by cases i <;> simp [a,l]
  have rc (i : Bool) : R i=b := by cases i <;> simp [b,r]
  let U := rows L E
  let W := rows R (fun x y => E y x)
  have pu (x : Side) : x∈U ↔ x≠a ∧ E x b := by
    constructor
    · intro h
      exact ⟨(mem_filter.mp h).2.1 false,(mem_filter.mp h).2.2 b⟩
    · rintro ⟨h,eb⟩
      exact mem_filter.mpr ⟨mem_univ _,⟨fun i => by simpa only [lc] using h,
        fun y => if eq : y=b then eq ▸ eb else force x y false h eq⟩⟩
  have pw (y : Side) : y∈W ↔ y≠b ∧ E a y := by
    constructor
    · intro h
      exact ⟨(mem_filter.mp h).2.1 false,(mem_filter.mp h).2.2 a⟩
    · rintro ⟨h,ea⟩
      exact mem_filter.mpr ⟨mem_univ _,⟨fun i => by simpa only [rc] using h,
        fun x => if eq : x=a then eq ▸ ea else force x y false eq h⟩⟩
  obtain ⟨e,ab,kept⟩ := marked_perm (a:=a) (b:=b) U W (by simp [pu]) (by simp [pw]) sz
  have eqB (x : Side) : e x=b ↔ x=a := by rw [←ab,e.injective.eq_iff]
  have edge (x : Side) (hx : x≠a) : E x b ↔ E a (e x) := by
    have hn : e x≠b := fun h => hx ((eqB x).mp h)
    exact ⟨fun h => ((pw _).mp ((kept x).mp ((pu _).mpr ⟨hx,h⟩))).2,
      fun h => ((pu _).mp ((kept x).mpr ((pw _).mpr ⟨hn,h⟩))).2⟩
  apply reverses e (Equiv.refl _) (fun _ => rfl) (fun i => by simpa only [lc,Equiv.refl_apply,rc] using ab)
  intro x z
  by_cases xeq : x=a
  · subst x
    by_cases zeq : z=a
    · rw [zeq]
    · rw [ab]
      exact (edge z zeq).symm
  by_cases zeq : z=a
  · subst z
    rw [ab]
    exact edge x xeq
  exact iff_of_true (force x _ false xeq (fun h => zeq ((eqB z).mp h)))
    (force z _ false zeq (fun h => xeq ((eqB x).mp h)))

private theorem bin_inj {f : Bool → Side} (h : f true≠f false) : Function.Injective f := by
  intro a b e
  cases a <;> cases b <;> simp_all [eq_comm]

/-- On two flanks of size six, each middle sees five vertices on either
side. Symmetry of the bidegree multiset already forces self-duality for
every transitive choice of the remaining low/high comparisons. -/
theorem five_neighbors {L R : Bool → Side} {E : Side → Side → Prop} (force : Forced L R E)
    (symmetric : degreeProfile (shape L R E)=degreeProfile (flipRel (shape L R E))) :
    Nonempty (shape L R E ≃r flipRel (shape L R E)) := by
  have eq := equal_rows symmetric
  by_cases l : L true=L false
  · by_cases r : R true=R false
    · exact both_repeat l r force eq
    · exact False.elim ((repeated l (bin_inj r) force).ne eq.symm)
  · by_cases r : R true=R false
    · have rf : Forced R L (fun x y => E y x) := fun x y b a c => force y x b c a
      exact False.elim ((repeated r (bin_inj l) rf).ne eq)
    · exact distinct (bin_inj l) (bin_inj r) force

#print axioms five_neighbors
end
end DeckLocal.SeventeenCoverage.Holes

