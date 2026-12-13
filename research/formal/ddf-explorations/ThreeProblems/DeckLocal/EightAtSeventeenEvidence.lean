import DeckLocal.EightAtSeventeenReconstruct
import DeckFour.FiveOp

/-! Finite certificates for short resolving anchors. The extension search checks
one additional vertex at a time and retains only row-compatible images. -/

namespace DeckLocal.EightAtSeventeen.Evidence

open Finset DeckLocal.RigidCore

abbrev V := Fin 8

def key (a : ℕ) (i j : V) := (FiveCover.row a j.val).testBit i.val

abbrev Rel (a : ℕ) := FiveCover.triRel 8 a

def digit (code : ℕ) (x : Fin m) : V := ⟨(code >>> (3*x.val)) % 8, Nat.mod_lt _ (by decide)⟩

def maps {B : Type*} (a : ℕ) (inc : B → V) (ok : B → V → Bool) : List B → List (List V)
  | [] => [[]]
  | x::xs => (maps a inc ok xs).flatMap fun ys =>
      ((List.finRange 8).filter fun y => ok x y &&
        (key a y y == key a (inc x) (inc x)) &&
        (xs.zip ys).all (fun z =>
          (key a y z.2 == key a (inc x) (inc z.1)) &&
          (key a z.2 y == key a (inc z.1) (inc x)))).map (· :: ys)

private theorem zip_maps {B : Type*} (f : B → V) (xs : List B) :
    xs.zip (xs.map f) = xs.map fun x => (x,f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem maps_contains {B : Type*} {a : ℕ} {inc f : B → V} {ok : B → V → Bool}
    (copy : ∀ x y, Rel a (f x) (f y) ↔ Rel a (inc x) (inc y))
    (labels : ∀ x, ok x (f x) = true) (xs : List B) : xs.map f ∈ maps a inc ok xs := by
  have pair (x y : B) : key a (f x) (f y) = key a (inc x) (inc y) :=
    Bool.eq_iff_iff.mpr (copy x y)
  induction xs with
  | nil => simp [maps]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨xs.map f,ih,?_⟩
    apply List.mem_map.mpr
    refine ⟨f x,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,rfl⟩
    simp [labels,pair,zip_maps]

def listsCover {B : Type*} (a : ℕ) (inc : B → V) (ok : B → V → Bool)
    (xs : List B) (codes : List ℕ) : Bool :=
  (maps a inc ok xs).all fun ys => codes.any fun p => ys == xs.map (fun x => digit p (inc x))

theorem listed {B : Type*} {a : ℕ} {inc f : B → V} {ok : B → V → Bool} {xs : List B} {codes : List ℕ}
    (covered : listsCover a inc ok xs codes = true) (every : ∀ x, x ∈ xs)
    (copy : ∀ x y, Rel a (f x) (f y) ↔ Rel a (inc x) (inc y)) (labels : ∀ x, ok x (f x) = true) :
    ∃ p ∈ codes, ∀ x, f x = digit p (inc x) := by
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp ((List.all_eq_true.mp covered) _ (maps_contains copy labels xs))
  refine ⟨p,hp,?_⟩
  have same := List.map_eq_map_iff.mp (eq_of_beq he)
  exact fun x => same x (every x)

def valid (a p : ℕ) : Bool :=
  decide (Function.Injective (digit p : V → V)) &&
  decide (∀ i j : V, Rel a (digit p i) (digit p j) ↔ Rel a i j)

noncomputable def autoOf (a p : ℕ) (hp : valid a p = true) : Rel a ≃r Rel a := by
  obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp hp
  have inj := of_decide_eq_true hi
  exact ⟨Equiv.ofBijective (digit p : V → V) ⟨inj,Finite.surjective_of_injective inj⟩,
    @fun i j => of_decide_eq_true he i j⟩

def degree (a : ℕ) (x : V) : ℕ × ℕ :=
  ((univ.filter fun y : V => Rel a x y).card,(univ.filter fun y : V => Rel a y x).card)

theorem degree_preserved (a : ℕ) (g : Rel a ≃r Rel a) (x : V) : degree a x = degree a (g x) := by
  classical
  unfold degree
  apply Prod.ext <;> dsimp only
  all_goals
    apply Finset.card_bij (fun i _ => g i)
    · intro i hi
      simpa only [mem_filter,mem_univ,true_and,g.map_rel_iff] using hi
    · exact fun _ _ _ _ h => g.injective h
    · intro j hj
      refine ⟨g.symm j,?_,g.apply_symm_apply j⟩
      simp only [mem_filter,mem_univ,true_and] at *
      apply g.map_rel_iff.mp
      simpa only [g.apply_symm_apply] using hj

def fullCover (a : ℕ) (codes : List ℕ) : Bool :=
  listsCover a id (fun x y => degree a x == degree a y) (List.finRange 8) codes

theorem list_autos {a : ℕ} {codes : List ℕ} (covered : fullCover a codes = true) (g : Rel a ≃r Rel a) :
    ∃ p ∈ codes, ∀ i, g i = digit p i :=
  listed covered List.mem_finRange (fun _ _ => g.map_rel_iff) (fun i => beq_iff_eq.mpr (degree_preserved a g i))

theorem aut_bound {a : ℕ} {codes : List ℕ} (covered : fullCover a codes = true) :
    Fintype.card (Rel a ≃r Rel a) ≤ codes.length := by
  classical
  choose p hp eq using list_autos covered
  have injective : Function.Injective (fun g => (⟨p g,List.mem_toFinset.mpr (hp g)⟩ : {t // t ∈ codes.toFinset})) := by
    intro g h same
    apply RelIso.ext
    intro i
    exact (eq g i).trans ((congrArg (fun t => digit t i) (congrArg Subtype.val same)).trans (eq h i).symm)
  calc
    _ ≤ Fintype.card {t // t ∈ codes.toFinset} := Fintype.card_le_of_injective _ injective
    _ = codes.toFinset.card := Fintype.card_coe _
    _ ≤ codes.length := List.toFinset_card_le _

def moving (codes : List ℕ) (v : V) := codes.any fun p => digit p v != v

def traces (a b incCode : ℕ) (codes : List ℕ) : Bool :=
  decide (∀ v : V, moving codes v = true → ∀ u : V,
    (∀ j : Fin b, key a u (digit incCode j) = key a v (digit incCode j) ∧
      key a (digit incCode j) u = key a (digit incCode j) v) → u = v)

def anchored (a b incCode : ℕ) (codes : List ℕ) : Bool :=
  fullCover a codes && codes.all (valid a) && traces a b incCode codes &&
    listsCover a (digit incCode : Fin b → V) (fun _ _ => true) (List.finRange b) codes

theorem traced_of_certificate {a b incCode : ℕ} {codes : List ℕ} (hc : anchored a b incCode codes = true) :
    TracedAnchor (Rel a) (digit incCode : Fin b → V) (fun i => moving codes i = true) := by
  obtain ⟨left,sub⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨left,tr⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨full,autos⟩ := Bool.and_eq_true_iff.mp left
  constructor
  · intro u v hv same
    apply of_decide_eq_true tr v hv u
    intro j
    have h := same j
    exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg Prod.fst h)),Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg Prod.snd h))⟩
  · intro f copy
    obtain ⟨p,hp,same⟩ := listed sub List.mem_finRange copy (fun _ => rfl)
    exact ⟨autoOf a p ((List.all_eq_true.mp autos) _ hp),same⟩
  · intro i hi g
    obtain ⟨p,hp,same⟩ := list_autos full g
    rw [same]
    by_contra neq
    exact hi (List.any_eq_true.mpr ⟨p,hp,bne_iff_ne.mpr neq⟩)

theorem certificate_reconstruct {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.SameDeck r s 9)
    (hkn : 9 ≤ n) {a b incCode : ℕ} {codes : List ℕ} (hc : anchored a b incCode codes = true)
    (room : b + codes.length ≤ 9) (free : TwinFree (Rel a)) (cr : Fin n → V) (onto : Function.Surjective cr)
    (pull : ∀ x y, r x y ↔ Rel a (cr x) (cr y)) : Nonempty (r ≃r s) := by
  apply traced_aut_reconstruct deck hkn free cr onto pull (traced_of_certificate hc) (by decide)
  rw [Fintype.card_fin]
  apply (Nat.add_le_add_left (aut_bound _) _).trans room
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1).1

#print axioms certificate_reconstruct

end DeckLocal.EightAtSeventeen.Evidence
