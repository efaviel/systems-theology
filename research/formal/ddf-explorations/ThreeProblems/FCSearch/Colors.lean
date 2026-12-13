import FCSearch.FastReplay

/-! A coloring certificate for the unselected triples. Two triples can
share a color when their pair is incompatible or when their joint selection
completes a verified positive pattern. -/

namespace ThreeProblems.FCSearch.Colors

open ThreeProblems.FCSearch.Screen ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Hyper

set_option maxHeartbeats 2000000

abbrev Witness := Nat × Nat
def present (m i : Nat) := m.testBit i = true
def subsetBits (a b : Nat) := (a &&& b) == a

theorem present_of_subset {a b i : Nat} (sub : subsetBits a b) (on : present a i) : present b i :=
  bit_and_subset (beq_iff_eq.mp sub) on

def hit (cuts : Array Cut) (known i : Nat) : Bool :=
  cuts[i]?.any fun c => (c.key &&& known) == c.key

def hits (cuts : Array Cut) (known : Nat) (w : Witness) :=
  hit cuts (known ||| 2^w.1) w.2

def Known (P : Nat → Prop) (m : Nat) : Prop := ∀ i, present m i → P i

theorem add_known {P : Nat → Prop} {Y x : Nat} (h : Known P Y) (px : P x) :
    Known P (Y ||| 2^x) := by
  intro i hi
  simp only [present,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hi
  rcases hi with h' | rfl
  · exact h i h'
  · exact px

structure Row where
  point : Nat
  exceptions : List Witness

abbrev Group := List Row
def points (g : Group) : List Nat := g.map Row.point

def groupOK (C : Anchor) (cuts : Array Cut) (Y : Nat) : Group → Bool
  | [] => true
  | r::rs =>
    subsetBits (vertex C.neighbors r.point &&& Fast.pack (points rs))
      (Fast.pack (r.exceptions.map Prod.fst)) &&
    r.exceptions.all (hits cuts (Y ||| 2^r.point)) && groupOK C cuts Y rs

def Denies (cuts : Array Cut) (P : Nat → Prop) : Prop :=
  ∀ (Y id : Nat), hit cuts Y id = true → Known P Y → False

def adjacent (C : Anchor) (i j : Nat) := present (vertex C.neighbors i) j

theorem singleton_group {C : Anchor} {cuts : Array Cut} {P : Nat → Prop} {Y : Nat}
    (deny : Denies cuts P) (known : Known P Y) {g : Group} (checked : groupOK C cuts Y g = true)
    {i j : Nat} (hi : i ∈ points g) (hj : j ∈ points g) (pi : P i) (pj : P j)
    (ij : i ≠ j) (forward : adjacent C i j) (reverse : adjacent C j i) : False := by
  induction g with
  | nil => simp [points] at hi
  | cons r rs ih =>
    obtain ⟨⟨sub,all⟩,rest⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    have excludes (v : Nat) (hv : v ∈ points rs) (pv : P v) (pr : P r.point)
        (edge : adjacent C r.point v) : False := by
      have pb : present (vertex C.neighbors r.point &&& Fast.pack (points rs)) v := by
        simp only [present,Nat.testBit_and,Bool.and_eq_true]
        exact ⟨edge,(Fast.pack_bit _ _).mpr hv⟩
      have ex := (Fast.pack_bit _ v).mp (present_of_subset sub pb)
      obtain ⟨w,hw,he⟩ := List.mem_map.mp ex
      exact deny _ _ (List.all_eq_true.mp all w hw)
        (add_known (add_known known pr) (he.symm ▸ pv))
    change i ∈ r.point :: points rs at hi
    change j ∈ r.point :: points rs at hj
    rcases List.mem_cons.mp hi with h | hi <;> rcases List.mem_cons.mp hj with h' | hj
    · exact ij (h.trans h'.symm)
    · subst i
      exact excludes _ hj pj pi forward
    · subst j
      exact excludes _ hi pi pj reverse
    · exact ih rest hi hj

def groupUnion : List Group → Nat
  | [] => 0
  | g::gs => Fast.pack (points g) ||| groupUnion gs

theorem mem_groupUnion (gs : List Group) (i : Nat) :
    present (groupUnion gs) i ↔ ∃ g ∈ gs, i ∈ points g := by
  induction gs with
  | nil => simp [present,groupUnion]
  | cons g gs ih =>
    simp only [groupUnion,present,Nat.testBit_or,Bool.or_eq_true,Fast.pack_bit]
    change (i ∈ points g ∨ present (groupUnion gs) i) ↔ _
    rw [ih]
    simp

def fits (s : Finset Nat) (m : Nat) : Prop := ∀ i ∈ s, present m i
def clique (C : Anchor) (s : Finset Nat) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adjacent C i j

theorem colors_bound {C : Anchor} {cuts : Array Cut} {P : Nat → Prop} {Y A : Nat} {s : Finset Nat}
    (deny : Denies cuts P) (known : Known P Y) (pos : ∀ i ∈ s, P i) (reach : fits s A)
    (cl : clique C s) {gs : List Group} (covered : subsetBits A (groupUnion gs))
    (checked : gs.all (groupOK C cuts Y) = true) : s.card ≤ gs.length := by
  classical
  have locate (t : s) : ∃ j : Fin gs.length, t.val ∈ points gs[j.val] := by
    obtain ⟨g,hg,ht⟩ := (mem_groupUnion gs t.val).mp (present_of_subset covered (reach _ t.property))
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj⟩,ht⟩
  choose f hf using locate
  have inj : Function.Injective f := by
    intro u v eq
    by_contra neq
    have uv : u.val ≠ v.val := fun h => neq (Subtype.ext h)
    have hv := hf v
    rw [← eq] at hv
    exact singleton_group deny known (List.all_eq_true.mp checked _ (List.getElem_mem _))
      (hf u) hv (pos _ u.property) (pos _ v.property) uv
      (cl _ u.property _ v.property uv) (cl _ v.property _ u.property (Ne.symm uv))
  simpa using Fintype.card_le_of_injective f inj

inductive Tree where
  | few
  | stop (id : Nat)
  | colors (gs : List Group)
  | split (i : Nat) (withPoint withoutPoint : Tree)
  | restrict (live : Nat) (drops : List Witness) (child : Tree)

def verify (C : Anchor) (cuts : Array Cut) : Tree → Nat → Nat → Nat → Bool
  | .few,k,_,A => Fast.shortage k A
  | .stop id,_,Y,_ => hit cuts Y id
  | .colors gs,k,Y,A => gs.length < k && subsetBits A (groupUnion gs) && gs.all (groupOK C cuts Y)
  | .split _ _ _,0,_,_ => false
  | .split x l r,k+1,Y,A =>
    let rest := A ^^^ 2^x
    verify C cuts l k (Y ||| 2^x) (rest &&& vertex C.neighbors x) &&
      verify C cuts r (k+1) Y rest
  | .restrict live drops child,k,Y,A =>
    subsetBits A (live ||| Fast.pack (drops.map Prod.fst)) &&
    drops.all (hits cuts Y) && verify C cuts child k Y live

private theorem toggled {A x i : Nat} (ne : i ≠ x) (h : present A i) :
    present (A ^^^ 2^x) i := by simpa [present,Nat.testBit_xor,Ne.symm ne] using h

theorem verify_sound {C : Anchor} {cuts : Array Cut} {P : Nat → Prop}
    (deny : Denies cuts P) (t : Tree) {k Y A : Nat} {s : Finset Nat}
    (known : Known P Y) (pos : ∀ i ∈ s, P i) (reach : fits s A) (cl : clique C s)
    (card : s.card = k) (checked : verify C cuts t k Y A = true) : False := by
  induction t generalizing k Y A s with
  | few => exact (Nat.ne_of_lt (Fast.shortage_sound reach checked)) card
  | stop id => exact deny _ _ checked known
  | colors gs =>
    obtain ⟨⟨short,sub⟩,good⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    have low := colors_bound deny known pos reach cl sub good
    have high : gs.length < k := of_decide_eq_true short
    omega
  | restrict live drops child ih =>
    obtain ⟨⟨sub,clean⟩,pass⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    apply ih known pos _ cl card pass
    intro i hi
    have reached := present_of_subset sub (reach i hi)
    simp only [present,Nat.testBit_or,Bool.or_eq_true,Fast.pack_bit] at reached
    rcases reached with h | mem
    · exact h
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
      exact False.elim (deny _ _ (List.all_eq_true.mp clean w hw) (add_known known (eq.symm ▸ pos i hi)))
  | split x l r left right =>
    cases k with
    | zero => contradiction
    | succ k =>
      obtain ⟨chkL,chkR⟩ := Bool.and_eq_true_iff.mp checked
      by_cases hx : x ∈ s
      · apply left (s := s.erase x) (add_known known (pos x hx))
          (fun i hi => pos i (Finset.mem_of_mem_erase hi)) _
          (fun i hi j hj => cl i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          (by rw [Finset.card_erase_of_mem hx,card]; omega) chkL
        intro i hi
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
        simp only [present,Nat.testBit_and,Bool.and_eq_true]
        exact ⟨toggled ne (reach i mem),cl x hx i mem (Ne.symm ne)⟩
      · apply right known pos _ cl card chkR
        intro i hi
        exact toggled (fun eq => hx (eq ▸ hi)) (reach i hi)

end ThreeProblems.FCSearch.Colors
