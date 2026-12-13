import FCExact.Catalogue

/-!
# Isomorphism invariants for one-block catalogue extensions

An extension by one block can be rejected when deleting a different block
produces an invariant value absent from the preceding catalogue. The
remaining extensions carry explicit permutations into the next catalogue.
-/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

def Good (n : ℕ) (A : List ℕ) : Prop := A.Nodup ∧ ∀ a ∈ A, a < 2^n

private theorem decoded_inj {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (e : maskSet n a = maskSet n b) : a=b :=
  congrArg Fin.val ((maskSet_bijective n).injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) e)

theorem good_card {n : ℕ} {A : List ℕ} (h : Good n A) : (unpack n A).card = A.length := by
  unfold unpack maskFamily
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup h.1]
  intro a ha b hb e
  exact decoded_inj (h.2 a (List.mem_toFinset.mp ha)) (h.2 b (List.mem_toFinset.mp hb)) e

theorem good_cons {n g : ℕ} {A : List ℕ} (h : Good n A) (hg : g < 2^n) (hm : g ∉ A) :
    Good n (g :: A) :=
  ⟨List.nodup_cons.mpr ⟨hm,h.1⟩, by intro b hb; rcases List.mem_cons.mp hb with rfl|hb; exact hg; exact h.2 _ hb⟩

theorem good_erase {n g : ℕ} {A : List ℕ} (h : Good n A) : Good n (A.erase g) :=
  ⟨h.1.sublist (List.erase_sublist), fun a ha => h.2 a (List.mem_of_mem_erase ha)⟩

/-- An invariant only needs to agree on valid presentations related by a permutation. -/
structure Invariant (n : ℕ) where
  value : List ℕ → ℕ
  agrees {A B : List ℕ} : Good n A → Good n B → UpTo (unpack n A) B → value A = value B

/-- For an integer below 2^n the witness chooses the block to delete.
A larger integer stores a target index in its low sixteen bits after the
offset, with the point permutation in the remaining bits. -/
def branch (n : ℕ) (value : List ℕ → ℕ) (allowed : ℕ → Bool) (keep : Array (List ℕ))
    (A : List ℕ) (g w : ℕ) : Bool :=
  if A.contains g then true else
  if w < 2^n then A.contains w && !allowed (value (g :: A.erase w)) else
    let v := w - 2^n
    let p := v / 65536
    keep[v % 65536]?.any fun B => valid n p && matchesRow n p (g :: A) B true

theorem branch_sound {n k : ℕ} (inv : Invariant n) (allowed : ℕ → Bool)
    {parents : List (List ℕ)} {keep : Array (List ℕ)} {A : List ℕ} {g w : ℕ}
    (base : Covers n k parents)
    (hrows : ∀ B ∈ parents, Good n B ∧ allowed (inv.value B) = true)
    (hA : A ∈ parents) (hl : A.length = k) (hg : g < 2^n) (hm : g ∉ A)
    (checked : branch n inv.value allowed keep A g w)
    (unif : FourUniform (unpack n (g :: A))) (bad : HasDeficientExtension (unpack n (g :: A))) :
    Covered (unpack n (g :: A)) keep.toList := by
  have hbad : A.contains g = false := by simpa using hm
  simp only [branch, hbad, Bool.false_eq_true, ↓reduceIte] at checked
  split at checked
  next _ =>
    obtain ⟨hw, hn⟩ := Bool.and_eq_true_iff.mp checked
    have hw' : w ∈ A := by simpa using hw
    have hA' := (hrows A hA).1
    have hB := good_cons (good_erase (g := w) hA') hg (fun h => hm (List.mem_of_mem_erase h))
    let B := g :: A.erase w
    have sub : unpack n B ⊆ unpack n (g :: A) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_maskFamily.mp ht
      rcases List.mem_cons.mp hi with rfl | hi
      · exact mem_maskFamily.mpr ⟨_, by simp,rfl⟩
      · exact mem_maskFamily.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_of_mem_erase hi),rfl⟩
    have hcard : (unpack n B).card = k := by
      rw [good_card hB]
      simp only [List.length_cons, List.length_erase_of_mem hw']
      have hpos := List.length_pos_of_mem hw'
      omega
    obtain ⟨C,hC,e⟩ := base _ (fun t ht => unif t (sub ht)) hcard (deficient_subset sub bad)
    have eqv := inv.agrees hB (hrows C hC).1 e
    have pos := (hrows C hC).2
    rw [← eqv] at pos
    simp [pos] at hn
  next _ =>
    let v := w-2^n
    change (keep[v%65536]?.any _) = true at checked
    cases hh : keep[v%65536]? with
    | none => simp [hh] at checked
    | some B =>
      rw [hh] at checked
      obtain ⟨hv,hm⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨B, by simpa using Array.mem_of_getElem? hh, permutation hv, matches_equal hv hm⟩

/-- A row stores one base-sixteen digit per candidate block. Digits zero
through fourteen choose an index in the old block list. Digit fifteen
takes an explicit target and permutation from the second list. -/
def audit (n : ℕ) (value : List ℕ → ℕ) (allowed : ℕ → Bool) (keep : Array (List ℕ))
    (A : List ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, more => more.isEmpty
  | g :: gs, bits, more =>
    if bits % 16 = 15 then
      match more with
      | [] => false
      | w :: ws => branch n value allowed keep A g w && audit n value allowed keep A gs (bits/16) ws
    else
      branch n value allowed keep A g (A[bits%16]?.getD 0) &&
        audit n value allowed keep A gs (bits/16) more

theorem audit_at {n : ℕ} {value : List ℕ → ℕ} {allowed : ℕ → Bool}
    {keep : Array (List ℕ)} {A blocks more : List ℕ} {bits g : ℕ}
    (h : audit n value allowed keep A blocks bits more = true) (hg : g ∈ blocks) :
    ∃ w, branch n value allowed keep A g w = true := by
  induction blocks generalizing bits more with
  | nil => simp at hg
  | cons b bs ih =>
    cases more with
    | nil =>
      by_cases hh : bits % 16 = 15
      · simp [audit, hh] at h
      · simp only [audit, hh, ↓reduceIte, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact ⟨_,h.1⟩
        · exact ih h.2 hmem
    | cons w ws =>
      by_cases hh : bits % 16 = 15
      · simp only [audit, hh, ↓reduceIte, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact ⟨_,h.1⟩
        · exact ih h.2 hmem
      · simp only [audit, hh, ↓reduceIte, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact ⟨_,h.1⟩
        · exact ih h.2 hmem

def layer (n : ℕ) (value : List ℕ → ℕ) (allowed : ℕ → Bool) (keep : Array (List ℕ))
    (blocks : List ℕ) : List (List ℕ) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | A :: parents, (bits,more) :: rest =>
    audit n value allowed keep A blocks bits more && layer n value allowed keep blocks parents rest
  | _, _ => false

theorem layer_at {n : ℕ} {value : List ℕ → ℕ} {allowed : ℕ → Bool}
    {keep : Array (List ℕ)} {blocks : List ℕ} {parents : List (List ℕ)}
    {cases : List (ℕ × List ℕ)} {A : List ℕ} {g : ℕ}
    (hk : layer n value allowed keep blocks parents cases)
    (ha : A ∈ parents) (hg : g ∈ blocks) : ∃ w, branch n value allowed keep A g w := by
  induction parents generalizing cases with
  | nil => simp at ha
  | cons B Bs ih =>
    cases cases with
    | nil => simp [layer] at hk
    | cons a rest =>
      obtain ⟨bits,more⟩ := a
      obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hk
      rcases List.mem_cons.mp ha with rfl|hmem
      · exact audit_at hb hg
      · exact ih ht hmem

theorem advance {n k : ℕ} (inv : Invariant n) (allowed : ℕ → Bool)
    {parents : List (List ℕ)} {keep : Array (List ℕ)} {blocks : List ℕ}
    (base : Covers n k parents)
    (hrows : ∀ B ∈ parents, Good n B ∧ allowed (inv.value B) = true)
    (full : ∀ b : Finset (Fin n), b.card = 4 → ∃ g ∈ blocks, g < 2^n ∧ maskSet n g = b)
    (cert : ∀ B ∈ parents, ∀ g ∈ blocks, ∃ w, branch n inv.value allowed keep B g w) :
    Covers n (k+1) keep.toList := by
  intro H uniform size deficient
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  let K := H.erase b
  have eraseSize : K.card = k := by simp [K, Finset.card_erase_of_mem hb, size]
  obtain ⟨parent, hp, e, he⟩ := base K
    (fun s hs => uniform s (Finset.mem_of_mem_erase hs)) eraseSize
    (deficient_subset (Finset.erase_subset _ _) deficient)
  obtain ⟨g,hg,hq,hmask⟩ := full (e.finsetCongr b) (by simpa using uniform b hb)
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
  have hl : parent.length = k := by
    rw [← good_card (hrows parent hp).1, ← he]
    simpa only [rename, Finset.card_map] using eraseSize
  have unif : FourUniform (unpack n (g :: parent)) := by
    rw [← hext]
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    simpa using uniform a ha
  obtain ⟨w,hw⟩ := cert parent hp g hg
  obtain ⟨row,hm,f,hf⟩ := branch_sound inv allowed base hrows hp hl hq absent hw unif
    (hext ▸ deficient_rename e deficient)
  refine ⟨row,hm,e.trans f,?_⟩
  rw [← rename_trans, hext, hf]

end ThreeProblems.FCNineCover

