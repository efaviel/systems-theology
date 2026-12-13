import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Masks
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Embedding

/-!
# Coverage of finite catalogues up to permutations

A numerical permutation records the image of point i in its ith four-bit
field, starting at the least significant bit. The certificate checker verifies
that these fields define an actual permutation. Families use ordinary subset
masks, with one integer per block.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCExact.Catalogue

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

abbrev unpack := maskFamily

def rename {n : Nat} (e : Equiv.Perm (Fin n)) (H : Family (Fin n)) : Family (Fin n) :=
  H.map e.finsetCongr.toEmbedding

def UpTo {n : Nat} (H : Family (Fin n)) (A : List Nat) : Prop :=
  ∃ e : Equiv.Perm (Fin n), rename e H = unpack n A

def Covered {n : Nat} (H : Family (Fin n)) (rows : List (List Nat)) : Prop :=
  ∃ row ∈ rows, UpTo H row

def Covers (n k : Nat) (rows : List (List Nat)) : Prop :=
  ∀ H : Family (Fin n), FourUniform H → H.card = k → HasDeficientExtension H → Covered H rows

theorem rename_trans {n : Nat} (e f : Equiv.Perm (Fin n)) (H : Family (Fin n)) :
    rename f (rename e H) = rename (e.trans f) H := by
  rw [rename, rename, Finset.map_map, rename]
  congr 1
  apply Function.Embedding.ext
  intro a
  change (a.map e.toEmbedding).map f.toEmbedding = a.map (e.trans f).toEmbedding
  rw [Finset.map_map]
  rfl

@[simp] theorem rename_refl {n : Nat} (H : Family (Fin n)) :
    rename (Equiv.refl _) H = H := by simp [rename]

@[simp] theorem rename_insert {n : Nat} (e : Equiv.Perm (Fin n)) (a : Finset (Fin n))
    (H : Family (Fin n)) : rename e (insert a H) = insert (e.finsetCongr a) (rename e H) := by
  simp [rename]

@[simp] theorem unpack_cons (n a : Nat) (A : List Nat) :
    unpack n (a :: A) = insert (maskSet n a) (unpack n A) := by simp [unpack, maskFamily]

@[simp] theorem unpack_nil (n : Nat) : unpack n [] = ∅ := by simp [unpack, maskFamily]

theorem covers_zero (n : Nat) : Covers n 0 [[]] := by
  intro H _ hc _
  obtain rfl := Finset.card_eq_zero.mp hc
  exact ⟨[], by simp, Equiv.refl _, by simp⟩

def point (p i : Nat) : Nat := (p >>> (4 * i)) % 16

/-- The check establishes range and pairwise distinctness of the fields. -/
def valid (n p : Nat) : Bool := (List.range n).all fun i =>
  decide (point p i < n) && (List.range i).all fun j => decide (point p j ≠ point p i)

private theorem fields {n p : Nat} (h : valid n p) :
    ∀ i < n, point p i < n ∧ ∀ j < i, point p j ≠ point p i := by
  simpa [valid, List.all_eq_true] using h

noncomputable def permutation {n p : Nat} (h : valid n p) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => ⟨point p i.val, (fields h i i.isLt).1⟩
  Equiv.ofBijective f (Function.Injective.bijective_of_finite (by
    intro i j hij
    have equal : point p i.val = point p j.val := congrArg Fin.val hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hi | he | hj
    · exact ((fields h j j.isLt).2 i hi equal).elim
    · exact he
    · exact ((fields h i i.isLt).2 j hj equal.symm).elim))

@[simp] theorem permutation_val {n p : Nat} (h : valid n p) (i : Fin n) :
    (permutation h i).val = point p i.val := rfl

/-- Preimage of a block under a numerical map, restricted to its first n fields. -/
def pull (p a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if a.testBit (point p n) then 2^n else 0) ||| pull p a n

theorem pull_testBit (p a i n : Nat) :
    (pull p a n).testBit i = (decide (i < n) && a.testBit (point p i)) := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull, Nat.testBit_or, ih]
    by_cases he : i = n
    · subst i
      cases a.testBit (point p n) <;> simp
    · have hn : n ≠ i := Ne.symm he
      have hi : i < n + 1 ↔ i < n := by omega
      cases a.testBit (point p n) <;> simp [hn, hi]

theorem image_pull {n p : Nat} (h : valid n p) (a : Nat) :
    (permutation h).finsetCongr (maskSet n (pull p a n)) = maskSet n a := by
  ext i
  obtain ⟨j, rfl⟩ := (permutation h).surjective i
  simp [pull_testBit]

/-- A pullback comparison checks small pattern containment. Its optional
converse certifies equality of two represented families. -/
def matchesRow (n p : Nat) (source target : List Nat) (exactMatch : Bool) : Bool :=
  let xs := target.map fun a => pull p a n
  xs.all source.contains && (!exactMatch || source.all xs.contains)

theorem matches_subset {n p : Nat} {source target : List Nat} {full : Bool}
    (h : valid n p) (hm : matchesRow n p source target full) :
    unpack n target ⊆ rename (permutation h) (unpack n source) := by
  have hsub : ∀ a ∈ target, pull p a n ∈ source := by
    simpa [List.all_eq_true] using (Bool.and_eq_true_iff.mp hm).1
  intro g hg
  obtain ⟨a, ha, rfl⟩ := mem_maskFamily.mp hg
  exact Finset.mem_map.mpr ⟨_, mem_maskFamily.mpr ⟨_,hsub a ha,rfl⟩, image_pull h a⟩

theorem matches_equal {n p : Nat} {source target : List Nat}
    (h : valid n p) (hm : matchesRow n p source target true) :
    rename (permutation h) (unpack n source) = unpack n target := by
  refine Finset.Subset.antisymm ?_ (matches_subset h hm)
  have hsub : ∀ s ∈ source, ∃ a ∈ target, pull p a n = s := by
    simpa [List.all_eq_true] using (Bool.and_eq_true_iff.mp hm).2
  intro g hg
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hg
  obtain ⟨s, hs, rfl⟩ := mem_maskFamily.mp hb
  obtain ⟨a, ha, rfl⟩ := hsub s hs
  exact mem_maskFamily.mpr ⟨a, ha, (image_pull h a).symm⟩

theorem deficient_subset {n : Nat} {A B : Family (Fin n)} (h : A ⊆ B)
    (bad : HasDeficientExtension B) : HasDeficientExtension A :=
  pullback_deficient (Function.Embedding.refl _) (by intro a ha; simpa using h ha) bad

theorem deficient_rename {n : Nat} (e : Equiv.Perm (Fin n)) {G : Family (Fin n)}
    (bad : HasDeficientExtension G) : HasDeficientExtension (rename e G) := by
  apply pullback_deficient e.symm.toEmbedding _ bad
  intro a ha
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp ha
  change (g.map e.toEmbedding).map e.symm.toEmbedding ∈ G
  rw [Finset.map_map]
  convert hg using 1
  simp

/-- The low bit selects a positive record. The next ten bits index its
table. Higher bits give the point permutation. -/
def branchOK (n : Nat) (keep bad : Array (List Nat)) (parent : List Nat) (g w : Nat) : Bool :=
  if parent.contains g then true else
    let j := (w >>> 1) % 1024
    let p := w >>> 11
    if w.testBit 0 then
      bad[j]?.any fun target => valid n p && matchesRow n p (g :: parent) target false
    else
      keep[j]?.any fun target => valid n p && matchesRow n p (g :: parent) target true

theorem branch_sound {n : Nat} {keep bad : Array (List Nat)} {parent : List Nat} {g w : Nat}
    (red : ∀ row ∈ bad, ¬ HasDeficientExtension (unpack n row)) (hg : g ∉ parent)
    (hw : branchOK n keep bad parent g w) (obs : HasDeficientExtension (unpack n (g :: parent))) :
    Covered (unpack n (g :: parent)) keep.toList := by
  let j := (w >>> 1) % 1024
  let p := w >>> 11
  unfold branchOK at hw
  have hfalse : parent.contains g = false := by simpa using hg
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hw
  by_cases positive : w.testBit 0
  · rw [ite_eq_left positive] at hw
    cases h : bad[j]? with
    | none => simp [j] at h; simp [h] at hw
    | some target =>
      change (bad[j]?.any _) = true at hw
      rw [h] at hw
      obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp hw
      exact False.elim (red target (Array.mem_of_getElem? h)
        (deficient_subset (matches_subset hv hm) (deficient_rename (permutation hv) obs)))
  · rw [ite_eq_right positive] at hw
    cases h : keep[j]? with
    | none => simp [j] at h; simp [h] at hw
    | some target =>
      change (keep[j]?.any _) = true at hw
      rw [h] at hw
      obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp hw
      exact ⟨target, by simpa using Array.mem_of_getElem? h, permutation hv, matches_equal hv hm⟩

/-- Length mismatches are detected. Each numerical witness refers to precisely
the corresponding four-set in the complete list. -/
def checkRow (n : Nat) (keep bad : Array (List Nat)) (parent : List Nat) :
    List Nat → List Nat → Bool
  | [], [] => true
  | g :: gs, w :: ws => branchOK n keep bad parent g w && checkRow n keep bad parent gs ws
  | _, _ => false

theorem checkRow_at {n : Nat} {keep bad : Array (List Nat)} {parent : List Nat}
    {gs ws : List Nat} (checked : checkRow n keep bad parent gs ws) {g} (hg : g ∈ gs) :
    ∃ w, branchOK n keep bad parent g w := by
  induction gs generalizing ws with
  | nil => simp at hg
  | cons x xs ih =>
    cases ws with
    | nil => simp [checkRow] at checked
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨y,head⟩
      · exact ih tail h

def checkLayer (n : Nat) (keep bad : Array (List Nat)) (gs : List Nat) :
    List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: as, w :: ws => checkRow n keep bad a gs w && checkLayer n keep bad gs as ws
  | _, _ => false

theorem checkLayer_at {n : Nat} {keep bad : Array (List Nat)} {blocks : List Nat}
    {parents ws : List (List Nat)} (chk : checkLayer n keep bad blocks parents ws)
    {a} (hp : a ∈ parents) {g} (hg : g ∈ blocks) : ∃ w, branchOK n keep bad a g w := by
  induction parents generalizing ws with
  | nil => simp at hp
  | cons x xs ih =>
    cases ws with
    | nil => simp [checkLayer] at chk
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp chk
      rcases List.mem_cons.mp hp with rfl | h
      · exact checkRow_at head hg
      · exact ih tail h

/-- Completeness by one-block extension. Zero-copy use of arbitrary
subfamilies here avoids a requirement to trust the source catalogue. -/
theorem next_layer {n k : Nat} {keep bad : Array (List Nat)} {blocks : List Nat}
    {parents ws : List (List Nat)} (base : Covers n k parents)
    (full : ∀ b : Finset (Fin n), b.card = 4 → ∃ g ∈ blocks, maskSet n g = b)
    (red : ∀ row ∈ bad, ¬ HasDeficientExtension (unpack n row))
    (chk : checkLayer n keep bad blocks parents ws) : Covers n (k+1) keep.toList := by
  intro H uniform size deficient
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  let K := H.erase b
  have eraseSize : K.card = k := by simp [K, Finset.card_erase_of_mem hb, size]
  obtain ⟨parent, hp, e, he⟩ := base K
    (fun s hs => uniform s (Finset.mem_of_mem_erase hs)) eraseSize
    (deficient_subset (Finset.erase_subset _ _) deficient)
  obtain ⟨g,hg,hmask⟩ := full (e.finsetCongr b) (by simpa using uniform b hb)
  have hext : rename e H = unpack n (g :: parent) := by
    calc
      _ = rename e (insert b K) := by rw [show insert b K = H from Finset.insert_erase hb]
      _ = _ := by rw [rename_insert, he, unpack_cons, hmask]
  have absent : g ∉ parent := by
    intro h
    have hm : e.finsetCongr b ∈ unpack n parent := mem_maskFamily.mpr ⟨g, h, hmask⟩
    rw [← he] at hm
    apply Finset.notMem_erase b H
    change e.finsetCongr.toEmbedding b ∈ K.map e.finsetCongr.toEmbedding at hm
    obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hm
    exact Eq.mp (congrArg (fun z => z ∈ K) (e.finsetCongr.injective hab)) ha
  obtain ⟨w,hw⟩ := checkLayer_at chk hp hg
  obtain ⟨row,hm,f,hf⟩ := branch_sound red absent hw (hext ▸ deficient_rename e deficient)
  refine ⟨row,hm,e.trans f,?_⟩
  rw [← rename_trans, hext, hf]

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCExact.Catalogue




