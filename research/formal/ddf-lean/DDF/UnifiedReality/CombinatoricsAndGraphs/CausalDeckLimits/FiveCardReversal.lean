import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# The five-card reversal threshold

For strict finite orders with no four-element chain, two minima and two maxima
and disjoint sets of extrema, an ordinary directed deck detects reversal for
every card size at least five. A single fourteen-point order witnesses failure
at every smaller size. The upper proof uses weighted observations directly at
the supplied card size. Three integer statistics characterize self-duality in this class.
The finite lower proof checks the five smaller decks.
-/

section
namespace DeckLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

set_option maxHeartbeats 2000000

variable {ι : Type*} [Fintype ι]
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

abbrev Weight (ι : Type*) := (ι → ι → Bool) → (ι → ι → Bool) → ℕ

def supp {α : Type*} [DecidableEq α] (f : ι → α) : Finset α := univ.image f

def value {α : Type*} [DecidableEq α] (W : Weight ι)
    (q : α → α → Prop) [DecidableRel q] (f : ι → α) : ℕ :=
  W (fun i j => decide (f i = f j)) (fun i j => decide (q (f i) (f j)))

noncomputable def tuples (ι : Type*) [Fintype ι] (m t : ℕ) : Finset (ι → Fin m) := by
  classical exact univ.filter (fun f => (supp f).card = t)

noncomputable def inside (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (t : ℕ) (U : Finset (Fin n)) : ℕ := by
  classical exact ∑ f ∈ (tuples ι n t).filter (fun f => supp f ⊆ U), value W q f

def matrixValue (W : Weight ι) (M : List (List Bool)) (f : ι → Fin k) : ℕ :=
  W (fun i j => decide (f i = f j))
    (fun i j => (M.getD (f i).val []).getD (f j).val false)

theorem equiv_supp {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (f : ι → α) :
    supp (g ∘ f) = (supp f).image g := by
  simp [supp,Finset.image_image,Function.comp_def]

theorem matrix_inside (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] (t : ℕ) (l : List (Fin n)) (hn : l.Nodup) (hk : l.length = k) :
    (∑ f ∈ tuples ι k t, matrixValue W (cardMatrix q l) f) =
      inside W q t l.toFinset := by
  classical
  subst k
  unfold inside
  have membership (f : ι → Fin l.length) :
      (l.get ∘ f) ∈ (tuples ι n t).filter (fun g => supp g ⊆ l.toFinset) ↔
        f ∈ tuples ι l.length t := by
    have sub : supp (l.get ∘ f) ⊆ l.toFinset := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (l.get_mem _)
    have card : (supp (l.get ∘ f)).card = (supp f).card := by
      rw [equiv_supp,Finset.card_image_of_injective _ hn.injective_get]
    simp only [tuples,Finset.mem_filter,Finset.mem_univ,true_and,card,sub,and_true]
  apply Finset.sum_bij (fun f _ => l.get ∘ f)
  · exact fun f hf => (membership f).mpr hf
  · intro f _ g _ eq
    exact funext fun i => hn.injective_get (congrFun eq i)
  · intro g hg
    have sub := (Finset.mem_filter.mp hg).2
    have pre (i) : ∃ j, l.get j = g i := List.mem_iff_get.mp (List.mem_toFinset.mp
      (sub (Finset.mem_image_of_mem g (Finset.mem_univ i))))
    choose f hf using pre
    have eq : l.get ∘ f = g := funext hf
    exact ⟨f,(membership f).mp (by simpa only [eq] using hg),eq⟩
  · intro f _
    unfold matrixValue value
    congr 1
    · funext i j
      exact decide_eq_decide.mpr hn.injective_get.eq_iff.symm
    · funext i j
      simp [cardMatrix]

theorem sum_cards (k : ℕ) (F : Finset (Fin n) → ℕ) :
    ((eventCards n k).map (fun l => F l.toFinset)).sum =
      ∑ U ∈ (univ : Finset (Fin n)).powersetCard k, F U := by
  let u : Finset (Fin n) := univ
  change _ = ((u.powersetCard k).val.map F).sum
  have hu := Finset.map_val_val_powersetCard u k
  calc
    _ = ((u.val.powersetCard k).map (fun S => F S.toFinset)).sum := by
      simp only [u,Finset.val_univ_fin,Multiset.powersetCard_coe,Multiset.map_coe,
        Multiset.sum_coe,eventCards,List.map_map,Function.comp_def]
      rfl
    _ = _ := by rw [← hu,Multiset.map_map]; simp

theorem inside_agrees (hd : SameDeck r s k) (W : Weight ι) (t : ℕ) :
    ∑ U ∈ univ.powersetCard k, inside W r t U =
      ∑ U ∈ univ.powersetCard k, inside W s t U := by
  classical
  obtain ⟨f,g,hf,hg,hm⟩ := hd
  let V := fun M => ∑ z ∈ tuples ι k t, matrixValue W M z
  have align (q : Fin n → Fin n → Prop) [DecidableRel q]
      (p : List (Fin n) → List (Fin n)) (hp : ∀ l, (p l).Perm l) :
      ((eventCards n k).map (fun l => V (cardMatrix q (p l)))).sum =
        ∑ U ∈ univ.powersetCard k, inside W q t U := by
    rw [← sum_cards]
    congr 1
    apply List.map_congr_left
    intro l h
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp h
    have nodup := ((List.pairwise_lt_finRange n).sublist sub).nodup
    have eq : (p l).toFinset = l.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact (hp l).mem_iff
    exact (matrix_inside W q t (p l) ((hp l).nodup_iff.mpr nodup)
      ((hp l).length_eq.trans len)).trans (congrArg (inside W q t) eq)
  have eq := (hm.map V).sum_eq
  simp only [List.map_map,Function.comp_def] at eq
  exact (align r f hf).symm.trans (eq.trans (align s g hg))

theorem extension_sum (W : Weight ι) (q : Fin n → Fin n → Prop)
    [DecidableRel q] {t : ℕ} (ht : t ≤ k) :
    ∑ U ∈ univ.powersetCard k, inside W q t U =
      (n-t).choose (k-t) * ∑ f ∈ tuples ι n t, value W q f := by
  classical
  let U : Finset (Fin n) := univ
  calc
    _ = ∑ S ∈ U.powersetCard k, ∑ f ∈ tuples ι n t,
        if supp f ⊆ S then value W q f else 0 := by
      simp only [inside,Finset.sum_filter,U]
    _ = ∑ f ∈ tuples ι n t, ∑ S ∈ (U.powersetCard k).filter (supp f ⊆ ·),
        value W q f := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ = ∑ f ∈ tuples ι n t, (n-t).choose (k-t) * value W q f := by
      apply Finset.sum_congr rfl
      intro f hf
      have he : (supp f).card = t := (Finset.mem_filter.mp hf).2
      rw [Finset.sum_const,smul_eq_mul,
        Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simpa only [he] using ht),he]
      simp
    _ = _ := (Finset.mul_sum ..).symm

open scoped Classical in
/-- Equality and directed adjacency are observed on every ordered tuple.
When some tuple entries coincide, its number of extensions to a k-card is
computed using the number of distinct vertices in the tuple. -/
theorem allMapWeight_eq (h : SameDeck r s k) (hkn : k ≤ n)
    (W : (ι → ι → Bool) → (ι → ι → Bool) → ℕ) (hι : Fintype.card ι ≤ k) :
    (∑ f : ι → Fin n, W (fun i j => decide (f i = f j)) (fun i j => decide (r (f i) (f j)))) =
      ∑ f : ι → Fin n, W (fun i j => decide (f i = f j)) (fun i j => decide (s (f i) (f j))) := by
  classical
  have total (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ f : ι → Fin n, value W q f) =
        ∑ t ∈ range (k+1), ∑ f ∈ tuples ι n t, value W q f := by
    have bounds (f : ι → Fin n) (_ : f ∈ (univ : Finset (ι → Fin n))) :
        (supp f).card ∈ range (k+1) := by
      apply Finset.mem_range.mpr
      have hc : (supp f).card ≤ Fintype.card ι := by
        simpa only [supp,Finset.card_univ] using (Finset.card_image_le (s := univ) (f := f))
      exact Nat.lt_succ_of_le (hc.trans hι)
    exact (Finset.sum_fiberwise_of_maps_to bounds (value W q)).symm
  change (∑ f : ι → Fin n, value W r f) = ∑ f : ι → Fin n, value W s f
  rw [total,total]
  apply Finset.sum_congr rfl
  intro t ht
  have he : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have eq := inside_agrees h W t
  rw [extension_sum W r he,extension_sum W s he] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) eq

end DeckLocal
end

namespace ThreeProblems.Core.TwoByTwoAnchor

variable {n : ℕ}

def NoFour {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ w x y z,r w x → r x y → ¬r y z

end ThreeProblems.Core.TwoByTwoAnchor

namespace ThreeProblems.Core.TwoByTwoAnchor

variable {n : ℕ}

def bottoms {V : Type*} (r : V → V → Prop) : Set V := {x | ∀ y,¬r y x}

def tops {V : Type*} (r : V → V → Prop) : Set V := {x | ∀ y,¬r x y}

end ThreeProblems.Core.TwoByTwoAnchor

section
namespace FastChiral.TwoEnds

abbrev Tag := Option Bool
abbrev Table := Tag → Tag → Nat
abbrev Boundary := Bool → Bool → Bool
abbrev Middle (T : Table) := Σ a : Tag, Σ b : Tag, Fin (T a b)
abbrev Vertex (T : Table) := Bool ⊕ (Middle T ⊕ Bool)

def touches (i : Bool) (a : Tag) : Bool := a.isNone || a == some i

def raw (T : Table) (B : Boundary) : Vertex T → Vertex T → Prop
  | .inl i,.inr (.inl m) => touches i m.1 = true
  | .inr (.inl m),.inr (.inr j) => touches j m.2.1 = true
  | .inl i,.inr (.inr j) => B i j = true
  | _,_ => False

instance (T : Table) (B : Boundary) : DecidableRel (raw T B) := fun x y => by
  rcases x with x|(x|x) <;> rcases y with y|(y|y) <;> simp only [raw] <;> infer_instance

def transpose (T : Table) (B : Boundary) :
    Function.swap (raw T B) ≃r raw (Function.swap T) (Function.swap B) where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl ⟨a,b,i⟩) => .inr (.inl ⟨b,a,i⟩)
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr (.inl ⟨a,b,i⟩) => .inr (.inl ⟨b,a,i⟩)
    | .inr (.inr i) => .inl i
  left_inv z := by rcases z with i|(⟨a,b,i⟩|j) <;> rfl
  right_inv z := by rcases z with i|(⟨a,b,i⟩|j) <;> rfl
  map_rel_iff' := by
    rintro (i|(⟨a,b,i⟩|i)) (j|(⟨c,d,j⟩|j)) <;> rfl

def Lawful (T : Table) (B : Boundary) : Prop :=
  ∀ i j, 0<T (some i) (some j) → B i j=true

theorem lawful_of_trans {T : Table} {B : Boundary}
    (h : ∀ {a b c},raw T B a b → raw T B b c → raw T B a c) : Lawful T B := by
  intro i j pos
  let m : Middle T := ⟨some i,some j,⟨0,pos⟩⟩
  apply h (a:=.inl i) (b:=.inr (.inl m)) (c:=.inr (.inr j))
  · simp [m,raw,touches]
  · simp [m,raw,touches]

end FastChiral.TwoEnds
end

section
namespace ThreeProblems.Core.TwoByTwoAnchor

open FastChiral.TwoEnds
open scoped Classical
noncomputable section

private def mark (p : Bool → Bool) : FastChiral.TwoEnds.Tag :=
  if p false then if p true then none else some false else some true

private theorem read_mark (p : Bool → Bool) (has : ∃ i,p i=true) (i : Bool) :
    touches i (mark p)=p i := by
  cases a : p false <;> cases b : p true <;> cases i <;> simp_all [mark,touches]

theorem presentation {V : Type} [Fintype V] (r : V → V → Prop) [DecidableRel r]
    (short : NoFour r) (lo : (bottoms r).ncard=2) (hi : (tops r).ncard=2)
    (sep : Disjoint (bottoms r) (tops r)) :
    ∃ (T : Table) (B : FastChiral.TwoEnds.Boundary),Nonempty (r ≃r raw T B) := by
  classical
  let L : Bool ≃ bottoms r := Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard,lo]; decide)
  let H : Bool ≃ tops r := Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard,hi]; decide)
  let R := {x : V // x∉bottoms r}
  let Z := {x : R // x.1∉tops r}
  let value (z : Z) : V := z.1.1
  have witnesses (z : Z) : (∃ i,r (L i).1 (value z)) ∧ ∃ j,r (value z) (H j).1 := by
    have lower := z.1.2
    have upper := z.2
    change ¬∀ y,¬r y (value z) at lower
    change ¬∀ y,¬r (value z) y at upper
    push Not at lower upper
    obtain ⟨u,uz⟩ := lower
    obtain ⟨v,zv⟩ := upper
    have ul : u∈bottoms r := fun w wu => short _ _ _ _ wu uz zv
    have vh : v∈tops r := fun w vw => short _ _ _ _ uz zv vw
    obtain ⟨i,ei⟩ := L.surjective ⟨u,ul⟩
    obtain ⟨j,ej⟩ := H.surjective ⟨v,vh⟩
    exact ⟨⟨i,by rw [ei]; exact uz⟩,⟨j,by rw [ej]; exact zv⟩⟩
  let ltg (z : Z) := mark (fun i => decide (r (L i).1 (value z)))
  let htg (z : Z) := mark (fun i => decide (r (value z) (H i).1))
  have left (z : Z) (i : Bool) : touches i (ltg z)=decide (r (L i).1 (value z)) :=
    read_mark _ (by obtain ⟨j,e⟩ := (witnesses z).1; exact ⟨j,decide_eq_true e⟩) i
  have right (z : Z) (i : Bool) : touches i (htg z)=decide (r (value z) (H i).1) :=
    read_mark _ (by obtain ⟨j,e⟩ := (witnesses z).2; exact ⟨j,decide_eq_true e⟩) i
  let Row (a : FastChiral.TwoEnds.Tag) := {x : Z // ltg x=a}
  let Cell (a b : FastChiral.TwoEnds.Tag) := {x : Row a // htg x.1=b}
  let T (a b : FastChiral.TwoEnds.Tag) := Fintype.card (Cell a b)
  let key (a b : FastChiral.TwoEnds.Tag) : Fin (T a b) ≃ Cell a b := (Fintype.equivFin _).symm
  let gr (a : FastChiral.TwoEnds.Tag) : (Σ b,Fin (T a b)) ≃ Row a :=
    (Equiv.sigmaCongrRight (key a)).trans (Equiv.sigmaFiberEquiv (fun x : Row a => htg x.1))
  let g : Middle T ≃ Z := (Equiv.sigmaCongrRight gr).trans (Equiv.sigmaFiberEquiv ltg)
  have li (m : Middle T) : ltg (g m)=m.1 := (key _ _ m.2.2).1.2
  have hj (m : Middle T) : htg (g m)=m.2.1 := (key _ _ m.2.2).2
  let topR : tops r ≃ {z : R // ¬z.1∉tops r} := {
    toFun := fun z => ⟨⟨z.1,fun a => Set.disjoint_left.mp sep a z.2⟩,not_not_intro z.2⟩
    invFun := fun z => ⟨z.1.1,not_not.mp z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e : Vertex T ≃ V := (L.sumCongr ((g.sumCongr (H.trans topR)).trans
    (Equiv.sumCompl (fun x : R => x.1∉tops r)))).trans (Equiv.sumCompl (fun x => x∈bottoms r))
  let B (i j : Bool) := decide (r (L i).1 (H j).1)
  have antichain (u v : Z) : ¬r (value u) (value v) := by
    obtain ⟨i,iu⟩ := (witnesses u).1
    obtain ⟨j,vj⟩ := (witnesses v).2
    exact fun uv => short _ _ _ _ iu uv vj
  have agree : ∀ x y : Vertex T, r (e x) (e y) ↔ raw T B x y := by
    intro x y
    rcases x with i|(u|i) <;> rcases y with j|(v|j)
    · exact iff_false_intro ((L j).2 _)
    · change r (L i).1 (value (g v)) ↔ touches i v.1=true
      rw [←li v,left,decide_eq_true_eq]
    · change r (L i).1 (H j).1 ↔ decide (r (L i).1 (H j).1)=true
      simp only [decide_eq_true_eq]
    · exact iff_false_intro ((L j).2 _)
    · exact iff_false_intro (antichain (g u) (g v))
    · change r (value (g u)) (H j).1 ↔ touches j u.2.1=true
      rw [←hj u,right,decide_eq_true_eq]
    · exact iff_false_intro ((H i).2 _)
    · exact iff_false_intro ((H i).2 _)
    · exact iff_false_intro ((H i).2 _)
  let f : raw T B ≃r r := ⟨e,fun {_ _} => agree _ _⟩
  exact ⟨T,B,⟨f.symm⟩⟩

end
end ThreeProblems.Core.TwoByTwoAnchor
end

section
namespace FastChiral.TwoEnds

def bothReach (T : Table) (i : Bool) := T (some i) none + T none none

def cell (T : Table) (B : Boundary) (i j : Bool) := T (some i) (some j) + (B i j).toNat

def row (T : Table) (B : Boundary) (i : Bool) :=
  cell T B i false + cell T B i true + bothReach T i + T none (some false) + T none (some true)

def twoSum (f : Bool → Nat) := f false + f true

structure PairData (p d q e : Bool → Nat) : Prop where
  sumP : twoSum p=twoSum q
  prodP : twoSum (fun i => (p i)^2)=twoSum (fun i => (q i)^2)
  sumD : twoSum d=twoSum e
  prodD : twoSum (fun i => (d i)^2)=twoSum (fun i => (e i)^2)
  mixed : twoSum (fun i => p i*d i)=twoSum (fun i => q i*e i)

private theorem unordered {a b c d : Nat} (linear : a+b=c+d) (quadratic : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  zify at linear quadratic
  have z : 2*((a : Int)-c)*(a-d)=0 := by
    linear_combination quadratic - ((b : Int)+c+d-a)*linear
  rcases mul_eq_zero.mp z with mul|zero
  · rcases mul_eq_zero.mp mul with two|zero
    · norm_num at two
    · exact .inl ⟨by omega,by omega⟩
  · exact .inr ⟨by omega,by omega⟩

def turn (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else Equiv.refl _

private theorem decode {x y z t K : Nat} (xz : x*K+z=y*K+t) (lz : z<K) (lt : t<K) :
    x=y ∧ z=t := by
  have h := congrArg (· % K) xz
  simp [Nat.add_mod,Nat.mod_eq_of_lt lz,Nat.mod_eq_of_lt lt] at h
  obtain rfl := h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel xz),rfl⟩

theorem simultaneous {p d q e : Bool → Nat} (h : PairData p d q e) :
    ∃ b : Bool,∀ i, p i=q (turn b i) ∧ d i=e (turn b i) := by
  let K := 1+d false+d true+e false+e true
  let l := fun i => p i*K+d i
  let r := fun i => q i*K+e i
  have lin : l false+l true=r false+r true := by
    calc
      _ = twoSum p*K+twoSum d := by dsimp [l,twoSum]; ring
      _ = twoSum q*K+twoSum e := by rw [h.sumP,h.sumD]
      _ = _ := by dsimp [r,twoSum]; ring
  have sq : (l false)^2+(l true)^2=(r false)^2+(r true)^2 := by
    calc
      _ = twoSum (fun i => (p i)^2)*K^2 + 2*K*twoSum (fun i => p i*d i) + twoSum (fun i => (d i)^2) := by dsimp [l,twoSum]; ring
      _ = twoSum (fun i => (q i)^2)*K^2 + 2*K*twoSum (fun i => q i*e i) + twoSum (fun i => (e i)^2) := by rw [h.prodP,h.mixed,h.prodD]
      _ = _ := by dsimp [r,twoSum]; ring
  have dj (i) : d i<K := by cases i <;> dsimp [K] <;> omega
  have ej (i) : e i<K := by cases i <;> dsimp [K] <;> omega
  rcases unordered lin sq with ⟨f,t⟩|⟨f,t⟩
  · exact ⟨false,fun i => by cases i; exact decode f (dj _) (ej _); exact decode t (dj _) (ej _)⟩
  · exact ⟨true,fun i => by cases i; exact decode f (dj _) (ej _); exact decode t (dj _) (ej _)⟩

private theorem unpackCell {x y : Nat} {v w : Bool} (h : x+v.toNat=y+w.toNat)
    (vx : 0<x → v=true) (wy : 0<y → w=true) : x=y ∧ v=w := by
  cases v <;> cases w <;> simp_all

/-- Matching the marked populations and extremal degrees aligns every
incidence class and every optional extremal comparison. -/
theorem mirrorData {T : Table} {B : Boundary} (law : Lawful T B)
    (data : PairData (bothReach T) (row T B) (bothReach (Function.swap T))
      (row (Function.swap T) (Function.swap B))) :
    ∃ z : Bool,
      (∀ a b,T a b=T (b.map (turn z)) (a.map (turn z))) ∧
      (∀ i j,B i j=B (turn z j) (turn z i)) := by
  obtain ⟨z,match'⟩ := simultaneous data
  have m (i) : T (some i) none=T none (some (turn z i)) := by
    have h := (match' i).1
    simpa [bothReach,Function.swap] using h
  have total : T (some false) none+T (some true) none=T none (some false)+T none (some true) := by
    have g := data.sumP
    simp only [twoSum,bothReach,Function.swap] at g
    omega
  have w (i) : cell T B i false + cell T B i true =
      cell T B false (turn z i) + cell T B true (turn z i) := by
    have g := (match' i).2
    have p := (match' i).1
    unfold row at g
    change cell T B i false+cell T B i true+bothReach T i+_+_=
      cell T B false (turn z i)+cell T B true (turn z i)+bothReach (Function.swap T) (turn z i)+_+_ at g
    simp only [Function.swap] at g
    omega
  have swapped (i j) : cell T B i j=cell T B (turn z j) (turn z i) := by
    have h0 := w false
    have h1 := w true
    cases z <;> cases i <;> cases j <;> simp_all [turn] <;> omega
  have values (i j) := unpackCell (swapped i j) (law _ _) (law _ _)
  refine ⟨z,?_,fun i j => (values i j).2⟩
  rintro (_|i) (_|j)
  · rfl
  · change T none (some j)=T (some (turn z j)) none
    rw [m]
    cases z <;> cases j <;> rfl
  · exact m i
  · exact (values i j).1

end FastChiral.TwoEnds
end

section
namespace FastChiral.TwoEnds

open Finset
open scoped Classical
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

abbrev Weight (I : Type) := (I → I → Bool) → (I → I → Bool) → Nat

def total {I : Type} [Fintype I] (f : Weight I) (r : V → V → Prop) [DecidableRel r] : Nat :=
  ∑ z : I → V, f (fun i j => decide (z i=z j)) (fun i j => decide (r (z i) (z j)))

def Observes (k : Nat) (r : V → V → Prop) (s : W → W → Prop) [DecidableRel r] [DecidableRel s] : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I≤k → ∀ f : Weight I,total f r=total f s

/-- Weighted observations at a larger card size include every smaller observation. -/
theorem Observes.mono {j k : Nat} {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] (h : Observes k r s) (size : j ≤ k) : Observes j r s :=
  fun bound weight => h (bound.trans size) weight

theorem totalIso {I : Type} [Fintype I] (f : Weight I) {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : total f r = total f s := by
  classical
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl I) e.toEquiv)
  intro t
  apply congrArg₂ f
  · funext i j
    exact decide_eq_decide.mpr e.injective.eq_iff.symm
  · funext i j
    exact decide_eq_decide.mpr e.map_rel_iff.symm

theorem observesPresented {n k : Nat} {r s : Fin n → Fin n → Prop} {u : V → V → Prop}
    {v : W → W → Prop} [DecidableRel r] [DecidableRel s] [DecidableRel u] [DecidableRel v]
    (h : SameDeck r s k) (kn : k≤n) (l : r ≃r u) (t : s ≃r v) : Observes k u v := by
  intro I _ size f
  have eq : total f r = total f s := by
    unfold total
    convert! DeckLocal.allMapWeight_eq h kn f size using 1 <;> congr!
  exact (totalIso f l).symm.trans (eq.trans (totalIso f t))

private theorem project {I Z : Type} [Fintype I] [Fintype Z] (f : Weight I)
    (r : V → V → Prop) [DecidableRel r] (e : (I → V) ≃ Z) (g : Z → Nat)
    (h : ∀ x,f (fun i j => decide (x i=x j)) (fun i j => decide (r (x i) (x j)))=g (e x)) :
    total f r=∑ z,g z := by
  unfold total
  exact Fintype.sum_equiv e _ _ h

def edge (r : V → V → Prop) [DecidableRel r] (a b : V) : Nat := if r a b then 1 else 0

def degree (r : V → V → Prop) [DecidableRel r] (a : V) : Nat := ∑ b,edge r a b

def paths (r : V → V → Prop) [DecidableRel r] (x y z : V) : Nat :=
  ∑ m,edge r x m * edge r m y * edge r m z

def joint (r : V → V → Prop) [DecidableRel r] [DecidableEq V] (a b : Nat) : Nat :=
  ∑ x, ∑ y, ∑ z,if y=z then 0 else (paths r x y z)^a * (degree r x)^b

private abbrev Idx (a b : Nat) := Fin 3 ⊕ (Fin a ⊕ Fin b)

private def bit (v : Bool) : Nat := if v then 1 else 0

private def test (a b : Nat) : Weight (Idx a b) := fun E A =>
  if E (.inl 1) (.inl 2) then 0 else
    (∏ i : Fin a,bit (A (.inl 0) (.inr (.inl i))) *
      bit (A (.inr (.inl i)) (.inl 1)) * bit (A (.inr (.inl i)) (.inl 2))) *
    (∏ i : Fin b,bit (A (.inl 0) (.inr (.inr i))))

private def parts (a b : Nat) : (Idx a b → V) ≃ V × V × V × (Fin a → V) × (Fin b → V) where
  toFun f := (f (.inl 0),f (.inl 1),f (.inl 2),f ∘ Sum.inr ∘ Sum.inl,f ∘ Sum.inr ∘ Sum.inr)
  invFun p := Sum.elim ![p.1,p.2.1,p.2.2.1] (Sum.elim p.2.2.2.1 p.2.2.2.2)
  left_inv f := by
    funext i
    rcases i with i|(i|i)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv p := by rcases p with ⟨_,_,_,_,_⟩; rfl

private theorem joint_eq (r : V → V → Prop) [DecidableRel r] [DecidableEq V] (a b : Nat) :
    total (test a b) r = joint r a b := by
  let term := fun p : V × V × V × (Fin a → V) × (Fin b → V) =>
    if p.2.1=p.2.2.1 then 0 else
      (∏ i,edge r p.1 (p.2.2.2.1 i) * edge r (p.2.2.2.1 i) p.2.1 * edge r (p.2.2.2.1 i) p.2.2.1) *
      (∏ i,edge r p.1 (p.2.2.2.2 i))
  calc
    _ = ∑ p, term p := project _ _ (parts a b) _ (fun f => by
      simp [parts,term,test,bit,edge,Function.comp_def])
    _ = _ := by
      simp only [joint,Fintype.sum_prod_type,term]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      by_cases yz : y=z
      · simp [yz]
      · simp only [ite_eq_right yz,← mul_sum,← sum_mul]
        exact congrArg₂ (fun l h : Nat => l*h)
          (Fintype.sum_pow (fun m : V => edge r x m * edge r m y * edge r m z) a).symm
          (Fintype.sum_pow (edge r x) b).symm

theorem joint_agrees {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] [DecidableEq V] [DecidableEq W]
    {k a b : Nat} (h : Observes k r s) (fit : 3+a+b≤k) : joint r a b=joint s a b := by
  apply (joint_eq r a b).symm.trans
  apply Eq.trans _ (joint_eq s a b)
  apply h
  simpa [Idx,Nat.add_assoc] using fit

def stars (r : V → V → Prop) [DecidableRel r] (k : Nat) : Nat :=
  ∑ x,(degree r x)^k

private def starTest (k : Nat) : Weight (Unit ⊕ Fin k) := fun _ A =>
  ∏ i : Fin k, bit (A (.inl ()) (.inr i))

private def starParts (k : Nat) : (Unit ⊕ Fin k → V) ≃ V × (Fin k → V) where
  toFun f := (f (.inl ()),f ∘ Sum.inr)
  invFun p := Sum.elim (fun _ => p.1) p.2
  left_inv f := by funext i; rcases i with ⟨⟩|i <;> rfl
  right_inv p := by rcases p with ⟨_,_⟩; rfl

private theorem stars_eq (r : V → V → Prop) [DecidableRel r] (k : Nat) :
    total (starTest k) r=stars r k := by
  calc
    _ = ∑ p : V × (Fin k → V), ∏ i, edge r p.1 (p.2 i) :=
      project _ _ (starParts k) _ (fun f => by
        simp [starParts,starTest,bit,edge]
        congr!)
    _ = _ := by simp only [stars,Fintype.sum_prod_type,degree,Fintype.sum_pow]

theorem stars_agree {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s]
    {k d : Nat} (h : Observes k r s) (fit : 1+d≤k) : stars r d=stars s d := by
  apply (stars_eq r d).symm.trans
  apply Eq.trans _ (stars_eq s d)
  apply h
  simpa using fit

end

end FastChiral.TwoEnds
end

section
namespace FastChiral.TwoEnds

noncomputable section
open Finset

private theorem boolNat (b : Bool) : (if b=true then (1:Nat) else 0)=b.toNat := by cases b <;> rfl

private theorem bottomDegree (T : Table) (B : Boundary) (i) : degree (raw T B) (.inl i)=row T B i := by
  simp only [degree,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_option,Fintype.sum_bool]
  cases i <;> simp [edge,raw,touches,bothReach,row,cell,boolNat] <;> omega

private theorem middleDegree (T : Table) (B : Boundary) (m : Middle T) :
    degree (raw T B) (.inr (.inl m))=if m.2.1.isNone then 2 else 1 := by
  rcases m with ⟨a,_|j,t⟩
  · simp [degree,edge,raw,Fintype.sum_sum_type,touches]
  · cases j <;> simp [degree,edge,raw,Fintype.sum_sum_type,touches]

private theorem topDegree (T : Table) (B : Boundary) (j) :
    degree (raw T B) (.inr (.inr j))=0 := by
  simp [degree,edge,raw]

private def population (T : Table) (x y z : Vertex T) : Nat :=
  match x,y,z with
  | .inl i,.inr (.inr _),.inr (.inr _) => bothReach T i
  | _,_,_ => 0

private theorem population_eq (T : Table) (B : Boundary) {x y z : Vertex T} (ne : y≠z) :
    paths (raw T B) x y z=population T x y z := by
  rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> rcases z with k|(m''|k) <;>
    simp only [paths,Fintype.sum_sum_type,edge,raw,population,ite_false,mul_zero,zero_mul,
      sum_const_zero,zero_add,add_zero]
  cases i <;> cases j <;> cases k <;>
    simp_all [Fintype.sum_sigma,Fintype.sum_option,touches,bothReach] <;> omega

private def jointTerm (T : Table) (B : Boundary) (a b : Nat) (x y z : Vertex T) : Nat :=
  match x,y,z with
  | .inl i,.inr (.inr j),.inr (.inr k) =>
      if j=k then 0 else (bothReach T i)^a*(row T B i)^b
  | _,_,_ => 0

theorem jointRead (T : Table) (B : Boundary) (a b : Nat) (pos : a≠0) :
    joint (raw T B) a b=2*twoSum (fun i => (bothReach T i)^a*(row T B i)^b) := by
  have entry (x y z : Vertex T) : (if y=z then 0 else
      (paths (raw T B) x y z)^a*(degree (raw T B) x)^b) = jointTerm T B a b x y z := by
    by_cases yz : y=z
    · subst z
      rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> simp [jointTerm]
    · rw [ite_eq_right yz,population_eq T B yz]
      rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> rcases z with k|(m''|k) <;>
        simp_all [population,jointTerm,bottomDegree,zero_pow pos]
  simp only [joint,entry,Fintype.sum_sum_type,jointTerm,Fintype.sum_bool,sum_const_zero]
  simp [twoSum]
  ring

private def middleStars (T : Table) (k : Nat) :=
  2^k * (T none none + (T (some false) none + T (some true) none)) +
    (T none (some false) + T none (some true)) +
    (T (some false) (some false) + T (some false) (some true) +
      T (some true) (some false) + T (some true) (some true))

theorem starsRead (T : Table) (B : Boundary) (k : Nat) (pos : k≠0) :
    stars (raw T B) k=twoSum (fun i => (row T B i)^k)+middleStars T k := by
  simp [stars,Fintype.sum_sum_type,bottomDegree,middleDegree,topDegree,zero_pow pos,Fintype.sum_sigma,
    Fintype.sum_option,middleStars,twoSum]
  ring

private theorem middleSym {T : Table} (eq : twoSum (bothReach T)=twoSum (bothReach (Function.swap T))) (d : Nat) :
    middleStars T d=middleStars (Function.swap T) d := by
  have ef : T (some false) none + T (some true) none = T none (some false)+T none (some true) := by
    simp only [twoSum,bothReach,Function.swap] at eq
    omega
  simp only [middleStars,Function.swap,ef]
  ring

/-- Three common-successor statistics and the sum of squared outdegrees. -/
def fourReadings {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    Nat × Nat × Nat × Nat := (joint r 1 0, joint r 2 0, joint r 1 1, stars r 2)

theorem fourReadings_of_observes {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s]
    (h : Observes 5 r s) : fourReadings r = fourReadings s := by
  simp only [fourReadings, Prod.mk.injEq]
  exact ⟨joint_agrees (a := 1) (b := 0) h (by decide), joint_agrees (a := 2) (b := 0) h (by decide),
    joint_agrees (a := 1) (b := 1) h (by decide), stars_agree (d := 2) h (by decide)⟩

theorem fourReadings_congr {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s] (e : r ≃r s) :
    fourReadings r = fourReadings s :=
  fourReadings_of_observes (r := r) (s := s) (fun _ w => totalIso w e)

/-- The first star count counts every directed edge once in either orientation. -/
private theorem stars_one_reverse {V : Type} [Fintype V] (r : V → V → Prop) [DecidableRel r] :
    stars r 1 = stars (Function.swap r) 1 := by
  simp only [stars, pow_one, degree, edge, Function.swap]
  exact Finset.sum_comm

private theorem integralRoot {d a t : ℤ} (hd : d ≠ 0) (eq : a^2 = d^2*t) :
    ∃ k : ℤ, 0 ≤ k ∧ k^2 = t := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hq : (a : ℚ)^2 = (d : ℚ)^2 * (t : ℚ) := by exact_mod_cast eq
  have hs : IsSquare (t : ℚ) := by
    refine ⟨(a : ℚ)/d, ?_⟩
    field_simp
    nlinarith [hq]
  obtain ⟨k,hk⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨|k|, abs_nonneg _, by rw [sq_abs]; nlinarith [hk]⟩

private theorem smallEvenMultiple {l k w : ℤ} (pos : 0 < l) (lower : -l < w) (upper : w < l)
    (even : k%2=0) (eq : l*k=2*w) : w=0 := by
  have lo : -2 < k := by
    by_contra! h
    nlinarith [mul_nonneg pos.le (show 0 ≤ -2-k by omega)]
  have hi : k < 2 := by
    by_contra! h
    nlinarith [mul_nonneg pos.le (show 0 ≤ k-2 by omega)]
  have kz : k=0 := by omega
  simp [kz] at eq
  omega

private theorem projection {l f u v x y d : ℤ}
    (hd : d ≠ 0) (norm : v^2-u^2=d*l) (mix : v*y-u*x=d*(f-l))
    (cross : v*x-u*y=d*(f-2)) (fixed : 2*f=3*l+2) :
    l*(2*x-u-3*v)=2*(u-v) := by
  have eq : d*(l*x) = d*(v*(f-2)+u*(f-l)) := calc
    d*(l*x) = (v^2-u^2)*x := by rw [norm]; ring
    _ = v*(v*x-u*y)+u*(v*y-u*x) := by ring
    _ = d*(v*(f-2)+u*(f-l)) := by rw [cross,mix]; ring
  have scaled := mul_left_cancel₀ hd eq
  linear_combination 2*scaled + (v+u)*fixed

/-- The two moment identities imply that `f^2 - 6*l` is an integer square.
Its nonnegative root lies strictly between `f-4` and `f` and has the parity
of `f`. The remaining possibility `f-2` contradicts the mixed moment
unless the two first sums agree. -/
private theorem determinant_obstruction {l f u v x y d : ℤ} (room : 8 < l) (budget : l ≤ f)
    (parity : u%2=v%2) (minusLo : -l < u-v) (minusHi : u-v < l)
    (plusLo : -l < u+v) (plusHi : u+v < l)
    (norm : v^2-u^2=d*l) (mix : v*y-u*x=d*(f-l)) (stars : x^2-y^2=d*(2*f-l-6)) : d=0 := by
  by_contra hd
  have gram : (v*x-u*y)^2 = d^2*(f^2-6*l) := calc
    _ = (v*y-u*x)^2+(v^2-u^2)*(x^2-y^2) := by ring
    _ = _ := by rw [norm,mix,stars]; ring
  obtain ⟨k,hk,h2⟩ := integralRoot hd gram
  have below : k<f := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ k-f by omega) (show 0 ≤ k+f by omega)]
  have near : f-4<k := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ f-4-k by omega) (show 0 ≤ f-4+k by omega)]
  have par : k%2=f%2 := by
    rw [←Int.sq_emod_two k, ←Int.sq_emod_two f]
    omega
  have fixedK : k=f-2 := by omega
  have fixed : 2*f=3*l+2 := by rw [fixedK] at h2; nlinarith
  have factor : ((v*x-u*y)-d*(f-2))*((v*x-u*y)+d*(f-2))=0 := by
    have sq : (v*x-u*y)^2=(d*(f-2))^2 := by rw [gram, ←fixedK, mul_pow, h2]
    linear_combination sq
  have parity3 : (2*x-u-3*v)%2=0 := by omega
  have parityN : (2*x-u+3*v)%2=0 := by omega
  have zeroNorm : v^2-u^2=0 := by
    rcases mul_eq_zero.mp factor with pos|neg
    · have eq := projection hd norm mix (show v*x-u*y=d*(f-2) by linarith) fixed
      have diff := smallEvenMultiple (by omega : 0<l) minusLo minusHi parity3 eq
      have uv : u=v := by omega
      rw [uv]; ring
    · have norm' : (-v)^2-u^2=d*l := by simpa using norm
      have mix' : (-v)*(-y)-u*x=d*(f-l) := by simpa using mix
      have cross' : (-v)*x-u*(-y)=d*(f-2) := by linear_combination -neg
      have eq := projection hd norm' mix' cross' fixed
      have eq' : l*(2*x-u+3*v)=2*(u+v) := by linear_combination eq
      have plus := smallEvenMultiple (by omega : 0<l) plusLo plusHi parityN eq'
      have uv : u= -v := by omega
      rw [uv]; ring
  have zl : d*l=0 := norm.symm.trans zeroNorm
  exact (mul_ne_zero hd (by omega)) zl

/-- For two pairs of nonnegative readings, the quadratic and mixed data recover
their first sum in the presence of the directed-degree balance identities. -/
private theorem rowSumFromMoments {a b c d h i j k : Nat}
    (room : c+d ≤ h+i) (balance : h+i+a+b=j+k+c+d)
    (norm : a^2+b^2=c^2+d^2) (mix : a*h+b*i=c*j+d*k)
    (stars : h^2+i^2+3*(a+b)=j^2+k^2+3*(c+d)) : a+b=c+d := by
  by_contra different
  zify at room balance norm mix stars different
  set A : ℤ := (a : ℤ)
  set B : ℤ := (b : ℤ)
  set C : ℤ := (c : ℤ)
  set D : ℤ := (d : ℤ)
  set H : ℤ := (h : ℤ)
  set I : ℤ := (i : ℤ)
  set J : ℤ := (j : ℤ)
  set K : ℤ := (k : ℤ)
  change A+B≠C+D at different
  change C+D≤H+I at room
  change H+I+A+B=J+K+C+D at balance
  change A^2+B^2=C^2+D^2 at norm
  change A*H+B*I=C*J+D*K at mix
  change H^2+I^2+3*(A+B)=J^2+K^2+3*(C+D) at stars
  have nonneg : 0≤A ∧ 0≤B ∧ 0≤C ∧ 0≤D := by dsimp only [A,B,C,D]; exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have par : (A-B)%2=(C-D)%2 := by
    have hs := congrArg (fun x : ℤ => x%2) norm
    change (A^2+B^2)%2=(C^2+D^2)%2 at hs
    rw [Int.add_emod (A^2) (B^2) 2, Int.add_emod (C^2) (D^2) 2] at hs
    simp only [Int.sq_emod_two] at hs
    omega
  have large : 8 < A+B+C+D := by
    by_contra! small
    have gap (s t : ℤ) (nonnegT : 0 ≤ t) (sm : s+t ≤ 8) (apart : t+2 ≤ s) (bound : s^2 ≤ 2*t^2) : False := by
      nlinarith [mul_nonneg nonnegT (show 0 ≤ 3-t by omega),
        mul_nonneg (show 0 ≤ s-t-2 by omega) (show 0 ≤ s+t+2 by omega)]
    rcases lt_or_gt_of_ne different with lt|gt
    · exact gap (C+D) (A+B) (by omega) (by omega) (by omega)
        (by nlinarith [sq_nonneg (C-D), mul_nonneg nonneg.1 nonneg.2.1])
    · exact gap (A+B) (C+D) (by omega) (by omega) (by omega)
        (by nlinarith [sq_nonneg (A-B), mul_nonneg nonneg.2.2.1 nonneg.2.2.2])
  have low (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (eq : x^2=y^2) : x=y := (sq_eq_sq₀ hx hy).mp eq
  have abcd : 0<B+C := by
    by_contra! h0
    have b0 : B=0 := by omega
    have c0 : C=0 := by omega
    have same := low A D nonneg.1 nonneg.2.2.2 (by simpa [b0,c0] using norm)
    omega
  have badc : 0<A+D := by
    by_contra! h0
    have a0 : A=0 := by omega
    have d0 : D=0 := by omega
    have same := low B C nonneg.2.1 nonneg.2.2.1 (by simpa [a0,d0] using norm)
    omega
  have acbd : 0<B+D := by
    by_contra! h0
    have b0 : B=0 := by omega
    have d0 : D=0 := by omega
    have same := low A C nonneg.1 nonneg.2.2.1 (by simpa [b0,d0] using norm)
    omega
  have bdac : 0<A+C := by
    by_contra! h0
    have a0 : A=0 := by omega
    have c0 : C=0 := by omega
    have same := low B D nonneg.2.1 nonneg.2.2.2 (by simpa [a0,c0] using norm)
    omega
  have z := determinant_obstruction (l:=A+B+C+D) (f:=H+I+A+B) (u:=A-B) (v:=C-D)
    (x:=H-I) (y:=J-K) (d:=A+B-C-D) large (by omega) par
    (by omega) (by omega) (by omega) (by omega)
    (by linear_combination -2*norm)
    (by linear_combination -2*mix + (C+D)*balance)
    (by linear_combination 2*stars - (H+I+J+K+(A+B-C-D))*balance)
  omega

/-- The quadratic and mixed common-successor counts, followed by the sum of squared outdegrees. -/
def threeReadings {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    Nat × Nat × Nat := (fourReadings r).2

private theorem four_of_three (T : Table) (B : Boundary)
    (obs : threeReadings (raw T B) = threeReadings (raw (Function.swap T) (Function.swap B))) :
    fourReadings (raw T B) = fourReadings (raw (Function.swap T) (Function.swap B)) := by
  simp only [threeReadings, fourReadings, Prod.mk.injEq] at obs
  obtain ⟨q,m,s⟩ := obs
  simp only [fourReadings, Prod.mk.injEq]
  refine ⟨?_,q,m,s⟩
  simp only [jointRead _ _ _ _ (by decide : 1≠0), pow_one, mul_one, pow_zero, twoSum] at m ⊢
  simp only [jointRead _ _ _ _ (by decide : 2≠0), pow_zero, mul_one, twoSum] at q
  have norm := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) q
  have mix := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) m
  have room : bothReach (Function.swap T) false + bothReach (Function.swap T) true ≤
      row T B false + row T B true := by
    simp only [bothReach, row, cell, Function.swap]
    omega
  apply congrArg (2 * ·)
  refine rowSumFromMoments room ?_ norm mix ?_
  · simp only [bothReach,row,cell,Function.swap]
    omega
  · simp only [starsRead _ _ _ (by decide : 2≠0), twoSum] at s
    simp only [middleStars, bothReach, Function.swap] at s ⊢
    norm_num only [Nat.reducePow] at s
    omega

theorem pairDataOfFour {T : Table} {B : Boundary} (h : fourReadings (raw T B) = fourReadings (raw (Function.swap T) (Function.swap B))) :
    PairData (bothReach T) (row T B) (bothReach (Function.swap T)) (row (Function.swap T) (Function.swap B)) := by
  simp only [fourReadings, Prod.mk.injEq] at h
  obtain ⟨linear, quadratic, mixed, sq⟩ := h
  simp only [jointRead _ _ _ _ (by decide : 1≠0),pow_one,pow_zero,mul_one] at linear mixed
  simp only [jointRead _ _ _ _ (by decide : 2≠0),pow_zero,mul_one] at quadratic
  have lp := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) linear
  have qp := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) quadratic
  have mx := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) mixed
  have sl := (stars_one_reverse (raw T B)).trans
    (stars_agree (k := 2) (d := 1) (r := Function.swap (raw T B))
      (s := raw (Function.swap T) (Function.swap B)) (fun _ w => totalIso w (transpose T B)) (by decide))
  simp only [starsRead _ _ _ (by decide : 1≠0),pow_one,middleSym lp] at sl
  simp only [starsRead _ _ _ (by decide : 2≠0),middleSym lp] at sq
  exact ⟨lp,qp,Nat.add_right_cancel sl,Nat.add_right_cancel sq,mx⟩


theorem readout {T : Table} {B : Boundary} (h : Observes 5 (raw T B) (raw (Function.swap T) (Function.swap B))) :
    PairData (bothReach T) (row T B) (bothReach (Function.swap T)) (row (Function.swap T) (Function.swap B)) :=
  pairDataOfFour (fourReadings_of_observes h)
end
end FastChiral.TwoEnds
end

section
namespace FastChiral.TwoEnds

private theorem touchMap (p : Equiv.Perm Bool) (i : Bool) (a : Tag) :
    touches (p i) (a.map p)=touches i a := by
  cases a <;> simp [touches]

private def classes {T S : Table} (p : Equiv.Perm Bool)
    (h : ∀ a b,T a b=S (a.map p) (b.map p)) : Middle T ≃ Middle S :=
  Equiv.sigmaCongr (Equiv.optionCongr p) (fun a =>
    Equiv.sigmaCongr (Equiv.optionCongr p) (fun b => finCongr (h a b)))

private def align {T S : Table} {B C : Boundary} (p : Equiv.Perm Bool)
    (h : ∀ a b,T a b=S (a.map p) (b.map p))
    (hB : ∀ i j,B i j=C (p i) (p j)) : raw T B ≃r raw S C where
  toEquiv := Equiv.sumCongr p (Equiv.sumCongr (classes p h) p)
  map_rel_iff' := by
    rintro (i|(⟨a,b,i⟩|i)) (j|(⟨c,d,j⟩|j)) <;> try rfl
    · change touches (p i) (c.map p)=true ↔ touches i c=true
      rw [touchMap]
    · change C (p i) (p j)=true ↔ B i j=true
      rw [hB]
    · change touches (p j) (b.map p)=true ↔ touches j b=true
      rw [touchMap]

theorem reversalOfData {T : Table} {B : Boundary} (law : Lawful T B)
    (data : PairData (bothReach T) (row T B) (bothReach (Function.swap T))
      (row (Function.swap T) (Function.swap B))) :
    Nonempty (raw T B ≃r Function.swap (raw T B)) := by
  obtain ⟨s,mt,mb⟩ := mirrorData law data
  let g := align (T:=T) (S:=Function.swap T) (B:=B) (C:=Function.swap B) (turn s) mt mb
  exact ⟨g.trans (transpose T B).symm⟩

end FastChiral.TwoEnds
end

section
namespace FastChiral.TwoEnds

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- Four observed numbers suffice once the two-ended presentation is given. -/
theorem selfDualOfFourReadings {n : Nat} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (T : Table) (B : Boundary) (e : r ≃r raw T B) (ht : ∀ {a b c}, r a b → r b c → r a c)
    (same : fourReadings r = fourReadings (Function.swap r)) : Nonempty (r ≃r Function.swap r) := by
  let er : Function.swap r ≃r Function.swap (raw T B) := ⟨e.toEquiv,fun {_ _} => e.map_rel_iff⟩
  let target := er.trans (transpose T B)
  have law : Lawful T B := lawful_of_trans (fun h j => e.symm.map_rel_iff.mp
    (ht (e.symm.map_rel_iff.mpr h) (e.symm.map_rel_iff.mpr j)))
  have measured := (fourReadings_congr e).symm.trans (same.trans (fourReadings_congr target))
  obtain ⟨g⟩ := reversalOfData law (pairDataOfFour measured)
  exact ⟨e.trans (g.trans er.symm)⟩

/-- Five-deck mirror symmetry forces an actual reversal for any transitive
order with two extremal vertices on each side of one middle antichain.
The nine middle populations and four direct extremal comparisons are
arbitrary, subject only to transitivity. -/
theorem selfDualFromDeck {n k : Nat} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (T : Table) (B : Boundary) (e : r ≃r raw T B)
    (ht : ∀ {a b c},r a b → r b c → r a c)
    (deck : SameDeck r (Function.swap r) k) (room : k≤n) (five : 5≤k) :
    Nonempty (r ≃r Function.swap r) := by
  apply selfDualOfFourReadings T B e ht
  apply fourReadings_of_observes
  exact Observes.mono (k := k) (r := r) (s := Function.swap r)
    (observesPresented deck room (RelIso.refl r) (RelIso.refl (Function.swap r))) five

/-- The five-card specialization of the direct observation theorem. -/
theorem selfDual {n : Nat} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (T : Table) (B : Boundary) (e : r ≃r raw T B)
    (ht : ∀ {a b c}, r a b → r b c → r a c)
    (deck : SameDeck r (Function.swap r) 5) (room : 5 ≤ n) :
    Nonempty (r ≃r Function.swap r) :=
  selfDualFromDeck T B e ht deck room le_rfl

end FastChiral.TwoEnds
end

section
namespace FastChiral.SharpFour

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def mask : Nat → Nat
  | 0 => 12540
  | 1 => 16140
  | 2 | 6 | 8 | 9 => 4096
  | 3 | 7 | 10 | 11 => 8192
  | 4 | 5 => 12288
  | _ => 0

def r (x y : Fin 14) : Prop := (mask x.val).testBit y.val=true
instance : DecidableRel r := fun x y => by unfold r; infer_instance

def reversed (x y : Fin 14) : Prop := r y x
instance : DecidableRel reversed := fun x y => by unfold reversed; infer_instance

private def relation (b : Bool) (x y : Fin 14) : Prop := if b then reversed x y else r x y
private instance (b : Bool) : DecidableRel (relation b) := fun x y => by unfold relation; infer_instance

private def upperCode (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] : List (Fin 14) → Nat
  | [a,b,c,d] => (decide (q a b)).toNat + 2*(decide (q a c)).toNat + 4*(decide (q a d)).toNat +
      8*(decide (q b c)).toNat + 16*(decide (q b d)).toNat + 32*(decide (q c d)).toNat
  | _ => 0

private def orders : Array Nat := #[0,11,15,19,3,7,3,3,20,22,22,23,10,23,23,23,
  8,10,11,11,10,11,11,11,8,10,22,22,10,10,10,11,12,15,14,15,14,15,15,15,
  16,18,17,18,18,18,18,18,16,21,17,17,17,23,19,19,20,21,17,21,21,22,22,23]

/-- On a three-card with one comparison, place the source and target first.
The four-card lookup chooses a representative of each directed matrix orbit. -/
private def orderIndex (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] (l : List (Fin 14)) : Nat :=
  match l with
  | [a,b,c] =>
    if q a b then 0 else if q a c then (if q b c then 0 else 3) else (if q b c then 2 else 0)
  | _ => orders[upperCode q l]!

private def chooseOrder (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] (l : List (Fin 14)) :=
  (l.permutations'[orderIndex q l]?).getD l

private theorem choose_perm (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] (l : List (Fin 14)) :
    (chooseOrder q l).Perm l := by
  unfold chooseOrder
  generalize h : (l.permutations'[orderIndex q l]?) = v
  cases v with
  | none => exact List.Perm.refl _
  | some w => exact List.mem_permutations'.mp (List.mem_of_getElem? h)

private def arrange (b : Bool) (l : List (Fin 14)) :=
  chooseOrder (relation b) (if b then l.reverse else l)

private theorem arranged (b : Bool) (l : List (Fin 14)) : (arrange b l).Perm l := by
  cases b
  · exact choose_perm _ _
  · exact (choose_perm _ _).trans l.reverse_perm

private def cards (k : Nat) (b : Bool) :=
  (eventCards 14 k).map (fun l => cardMatrix (relation b) (arrange b l))

private abbrev Matrix := List (List Bool)

private def bump (a : Matrix) : List (Matrix × Nat) → List (Matrix × Nat)
  | [] => [(a,1)]
  | (b,n)::t => if a=b then (b,n+1)::t else (b,n)::bump a t

private def hist : List Matrix → List (Matrix × Nat)
  | [] => []
  | a::t => bump a (hist t)

private def readCount (a : Matrix) (h : List (Matrix × Nat)) : Nat :=
  (h.map (fun z => if z.1=a then z.2 else 0)).sum

private theorem addCount (a b : Matrix) (h : List (Matrix × Nat)) :
    readCount a (bump b h)=(if b=a then 1 else 0)+readCount a h := by
  induction h with
  | nil => by_cases e : b=a <;> simp [readCount,bump,e]
  | cons z t ih =>
    rcases z with ⟨c,n⟩
    by_cases e : b=c <;> by_cases f : b=a <;> by_cases g : c=a <;>
      simp_all [readCount,bump]; omega

private theorem histCount (a : Matrix) (l : List Matrix) : readCount a (hist l)=l.count a := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [hist,addCount,ih,List.count_cons,Nat.add_comm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ k : Fin 5, (hist (cards k.val false)).Perm (hist (cards k.val true)) := by decide +kernel

theorem throughFour {k : Nat} (hk : k ≤ 4) : SameDeck r reversed k := by
  refine ⟨arrange false,arrange true,arranged false,arranged true,?_⟩
  change (cards k false).Perm (cards k true)
  apply List.perm_iff_count.mpr
  intro m
  rw [←histCount,←histCount]
  exact ((checked ⟨k,by omega⟩).map _).sum_eq

theorem sameFour : SameDeck r reversed 4 := throughFour le_rfl

private def mark (q : Fin 14 → Fin 14 → Prop) : Prop :=
  ∃ x a b, a≠b ∧ q x a ∧ q x b ∧ ∃ u v, u≠v ∧ q a u ∧ q a v ∧ q b u ∧ q b v

private theorem rightClear : ¬mark reversed := by unfold mark; decide +kernel

theorem chiral : ¬Nonempty (r ≃r reversed) := by
  rintro ⟨e⟩
  apply rightClear
  refine ⟨e 0,e 4,e 5,e.injective.ne (by decide),e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide),
    e 12,e 13,e.injective.ne (by decide),e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide),
    e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide)⟩

theorem transitive : ∀ x y z,r x y → r y z → r x z := by decide +kernel
theorem irreflexive : ∀ x,¬r x x := by decide +kernel

end FastChiral.SharpFour
end

section
namespace FastChiral.SharpFour

open ThreeProblems.Core.TwoByTwoAnchor
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def order : DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.CausalSet (Fin 14) where
  before := r
  irrefl := irreflexive
  trans := fun h j => transitive _ _ _ h j
  finiteDiamond _ _ := Set.toFinite _

private theorem minimum_iff : ∀ x : Fin 14, (∀ y,¬r y x) ↔ x=0 ∨ x=1 := by decide +kernel

private theorem maximum_iff : ∀ x : Fin 14, (∀ y,¬r x y) ↔ x=12 ∨ x=13 := by decide +kernel

theorem shape : NoFour r ∧ (bottoms r).ncard=2 ∧ (tops r).ncard=2 ∧ Disjoint (bottoms r) (tops r) := by
  have lo : bottoms r=({0,1} : Set (Fin 14)) := by
    ext x
    exact minimum_iff x
  have hi : tops r=({12,13} : Set (Fin 14)) := by
    ext x
    exact maximum_iff x
  rw [lo,hi]
  refine ⟨?_,Set.ncard_pair (by decide),Set.ncard_pair (by decide),?_⟩
  · unfold NoFour
    decide +kernel
  · rw [Set.disjoint_left]
    rintro x (rfl|rfl) <;> decide

end FastChiral.SharpFour
end

section
namespace ThreeProblems.Core.TwoByTwoAnchor

open DeckLocal
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

def TwoEnds {α : Type} (r : α → α → Prop) : Prop :=
  NoFour r ∧ (bottoms r).ncard=2 ∧ (tops r).ncard=2 ∧ Disjoint (bottoms r) (tops r)

def DetectsReversal (k : ℕ) : Prop :=
  ∀ (n : ℕ) (P : CausalSet (Fin n)) [DecidableRel P.before], k≤n → TwoEnds P.before →
    SameDeck P.before (flipRel P.before) k → Nonempty (P.before ≃r flipRel P.before)

open FastChiral.TwoEnds in
/-- Three integer readings suffice to detect reversal in the two-ended class. -/
theorem selfDual_iff_threeReadings {n : Nat} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (shape : TwoEnds P.before) :
    Nonempty (P.before ≃r flipRel P.before) ↔ threeReadings P.before = threeReadings (flipRel P.before) := by
  constructor
  · rintro ⟨e⟩
    exact congrArg Prod.snd (fourReadings_congr e)
  · intro h
    obtain ⟨short,lo,hi,sep⟩ := shape
    obtain ⟨T,B,⟨e⟩⟩ := presentation P.before short lo hi sep
    let er : flipRel P.before ≃r Function.swap (raw T B) := ⟨e.toEquiv,fun {_ _} => e.map_rel_iff⟩
    let target := er.trans (transpose T B)
    have same := (congrArg Prod.snd (fourReadings_congr e)).symm.trans
      (h.trans (congrArg Prod.snd (fourReadings_congr target)))
    exact selfDualOfFourReadings T B e (fun u v => P.trans u v)
      ((fourReadings_congr e).trans ((four_of_three T B same).trans (fourReadings_congr target).symm))

open FastChiral.TwoEnds in
/-- On this class, four ambient integer statistics characterize actual time reversal. -/
theorem selfDual_iff_fourReadings {n : Nat} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (shape : TwoEnds P.before) :
    Nonempty (P.before ≃r flipRel P.before) ↔
      fourReadings P.before = fourReadings (flipRel P.before) := by
  constructor
  · rintro ⟨e⟩
    exact fourReadings_congr e
  · intro same
    obtain ⟨short,lo,hi,sep⟩ := shape
    obtain ⟨T,B,⟨e⟩⟩ := presentation P.before short lo hi sep
    exact selfDualOfFourReadings T B e (fun u v => P.trans u v) same

/-- Five and every larger budget suffice. Every smaller budget fails
on the same explicit fourteen-point strict order. -/
theorem exact_budget (k : ℕ) : DetectsReversal k ↔ 5 ≤ k := by
  constructor
  · intro detects
    by_contra! small
    have fit : k ≤ 14 := by omega
    have budget : k ≤ 4 := by omega
    have partialDeck := FastChiral.SharpFour.throughFour budget
    exact FastChiral.SharpFour.chiral (@detects 14 FastChiral.SharpFour.order
      (inferInstanceAs (DecidableRel FastChiral.SharpFour.r)) fit FastChiral.SharpFour.shape partialDeck)
  · intro ge n P _ room shape deck
    obtain ⟨short,lo,hi,sep⟩ := shape
    obtain ⟨T,B,⟨e⟩⟩ := presentation P.before short lo hi sep
    exact FastChiral.TwoEnds.selfDualFromDeck T B e (fun u v => P.trans u v) deck room ge

end ThreeProblems.Core.TwoByTwoAnchor
end

#print axioms ThreeProblems.Core.TwoByTwoAnchor.exact_budget

#print axioms ThreeProblems.Core.TwoByTwoAnchor.selfDual_iff_fourReadings

#print axioms ThreeProblems.Core.TwoByTwoAnchor.selfDual_iff_threeReadings

namespace DeckLocal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]


/-! Rooted samples allow a different linear form at every position. The
constant term is the weight for a repeated occurrence of the root. -/

private def rootedWeight (d : ℕ) (a b c : Fin d → ℕ)
    (E R : Option (Fin d) → Option (Fin d) → Bool) : ℕ :=
  ∏ i : Fin d, ((if E none (some i) then a i else 0) +
    (if R none (some i) then b i else 0) + (if R (some i) none then c i else 0))

private theorem rooted_sum (d : ℕ) (a b c : Fin d → ℕ)
    (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (∑ f : Option (Fin d) → Fin n,
      rootedWeight d a b c (fun i j => decide (f i = f j))
        (fun i j => decide (r (f i) (f j)))) =
    ((degreeProfile r).map (fun p => ∏ i, (a i + b i*p.1 + c i*p.2))).sum := by
  let w (i : Fin d) (x y : Fin n) :=
    (if x = y then a i else 0) + (if r x y then b i else 0) + (if r y x then c i else 0)
  let score (p : Fin n × (Fin d → Fin n)) := ∏ i : Fin d, w i p.1 (p.2 i)
  calc
    _ = ∑ p, score p := by
      apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option (Fin d) => Fin n))
      intro f
      simp only [rootedWeight,score,w,Equiv.piOptionEquivProd_apply,decide_eq_true_eq]
    _ = _ := by
      rw [Fintype.sum_prod_type,degreeProfile,Multiset.map_map]
      change (∑ x : Fin n, ∑ f : Fin d → Fin n, ∏ i : Fin d, w i x (f i)) =
        ∑ x : Fin n, ∏ i : Fin d, (a i + b i*outDeg r x + c i*inDeg r x)
      apply Finset.sum_congr rfl
      intro x _
      rw [← Fintype.prod_sum (fun (i : Fin d) (y : Fin n) => w i x y)]
      apply Finset.prod_congr rfl
      intro i _
      simp only [w,Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, outDeg, inDeg]
      ring

/-- Every mixed degree moment of total degree below k factors through the directed k-deck. -/
theorem degree_product (h : SameDeck r s k) (hkn : k ≤ n)
    (d : ℕ) (a b c : Fin d → ℕ) (hd : d < k) :
    ((degreeProfile r).map (fun p => ∏ i, (a i+b i*p.1+c i*p.2))).sum =
    ((degreeProfile s).map (fun p => ∏ i, (a i+b i*p.1+c i*p.2))).sum := by
  rw [← rooted_sum,← rooted_sum]
  have weights := DeckLocal.allMapWeight_eq h hkn (rootedWeight d a b c) (by simpa using hd)
  have eq : (fun (x y : Option (Fin d)) => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Option (Fin d))) := Subsingleton.elim _ _
  rw [eq] at weights
  exact weights

/-- A single affine degree score, including the fourth moment on five cards. -/
theorem degree_power (h : SameDeck r s k) (hkn : k ≤ n)
    (d a b c : ℕ) (hd : d < k) :
    ((degreeProfile r).map (fun p => (a+b*p.1+c*p.2)^d)).sum =
    ((degreeProfile s).map (fun p => (a+b*p.1+c*p.2)^d)).sum := by
  simpa using degree_product h hkn d (fun _ => a) (fun _ => b) (fun _ => c) hd

end DeckLocal
