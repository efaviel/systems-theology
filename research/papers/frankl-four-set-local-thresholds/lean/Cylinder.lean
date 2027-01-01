import TailSeeds

/-!
A cylinder is the inverse image of a local test under restriction.
All the numerical inputs to the certificate concern local tests only.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators symmDiff
open Finset

namespace PaperSeven.Lifting.Cylinder

variable {n k : ℕ}

def restrict (e : Fin k → Fin n) (s : Finset (Fin n)) : Finset (Fin k) :=
  univ.filter fun i => e i ∈ s

@[simp] theorem mem_restrict (e : Fin k → Fin n) (s : Finset (Fin n)) (i : Fin k) :
    i ∈ restrict e s ↔ e i ∈ s := by simp [restrict]

theorem restrict_union (e : Fin k → Fin n) (s t : Finset (Fin n)) :
    restrict e (s ∪ t) = restrict e s ∪ restrict e t := by
  ext
  simp

def cylinder (e : Fin k → Fin n) (B : Family (Fin k)) : Family (Fin n) :=
  univ.filter fun s => restrict e s ∈ B

@[simp] theorem mem_cylinder (e : Fin k → Fin n) (B : Family (Fin k)) (s : Finset (Fin n)) :
    s ∈ cylinder e B ↔ restrict e s ∈ B := by simp [cylinder]

theorem stable {G : Family (Fin n)} (e : Fin k → Fin n) (B : Family (Fin k))
    (ht : StableTest (G.image (restrict e)) B) : StableTest G (cylinder e B) := by
  constructor
  · intro a ha b hb
    rw [mem_cylinder, restrict_union]
    exact ht.1 _ ((mem_cylinder ..).mp ha) _ ((mem_cylinder ..).mp hb)
  · intro a ha g hg
    rw [mem_cylinder, restrict_union]
    exact ht.2 _ ((mem_cylinder ..).mp ha) _ (mem_image_of_mem _ hg)

theorem sum_inside (e : Fin k ↪ Fin n) (B : Family (Fin k))
    (f : Finset (Fin k) → ℤ) :
    (∑ s ∈ cylinder e B, f (restrict e s)) = (2:ℤ)^(n-k) * ∑ t ∈ B, f t := by
  let W := univ.map e
  let A := (univ \ W).powerset
  have ac : A.card = 2^(n-k) := by
    simp [A, W, card_sdiff_of_subset (subset_univ _)]
  have right (p : Finset (Fin k)) (q : Finset (Fin n)) (hq : q ∈ A) :
      restrict e (p.map e ∪ q) = p ∧ (p.map e ∪ q) \ W = q := by
    have free (x) (hx : x ∈ q) : x ∉ W := (mem_sdiff.mp (mem_powerset.mp hq hx)).2
    have disj (i : Fin k) : e i ∉ q :=
      fun h => free _ h (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    have sub : p.map e ⊆ W := map_subset_map.mpr (subset_univ p)
    constructor
    · ext i
      simp [disj i]
    · ext x
      rw [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx => h.2 (sub hx)), fun h => ⟨.inr h, free _ h⟩⟩
  have left (s : Finset (Fin n)) : (restrict e s).map e ∪ (s \ W) = s := by
    ext x
    rw [mem_union, mem_sdiff]
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact (mem_restrict ..).mp hi
      · exact hx.1
    · intro hx
      by_cases hw : x ∈ W
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hw
        exact .inl (mem_map.mpr ⟨i, (mem_restrict ..).mpr hx, rfl⟩)
      · exact .inr ⟨hx,hw⟩
  calc
    _ = ∑ p ∈ B ×ˢ A, f p.1 := by
      refine sum_bij' (fun s _ => (restrict e s, s \ W))
        (fun p _ => p.1.map e ∪ p.2) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        exact mem_product.mpr ⟨(mem_cylinder ..).mp hs,
          mem_powerset.mpr (sdiff_subset_sdiff (subset_univ s) Subset.rfl)⟩
      · intro p hp
        obtain ⟨hb,hq⟩ := mem_product.mp hp
        rw [mem_cylinder, (right p.1 p.2 hq).1]
        exact hb
      · exact fun s _ => left s
      · intro p hp
        obtain ⟨_,hq⟩ := mem_product.mp hp
        exact Prod.ext (right p.1 p.2 hq).1 (right p.1 p.2 hq).2
      · exact fun _ _ => rfl
    _ = _ := by simp [sum_product, sum_const, ac, mul_sum]

theorem inside (e : Fin k ↪ Fin n) (B : Family (Fin k)) (i : Fin k) :
    frequencyRow (cylinder e B) (e i) = (2:ℤ)^(n-k) * frequencyRow B i := by
  change (∑ s ∈ cylinder e B, if e i ∈ s then (1:ℤ) else -1) =
    _ * ∑ t ∈ B, if i ∈ t then (1:ℤ) else -1
  simpa only [mem_restrict] using
    sum_inside e B (fun s => if i ∈ s then (1:ℤ) else -1)

theorem outside (e : Fin k → Fin n) (B : Family (Fin k)) (x : Fin n)
    (missing : ∀ i, e i ≠ x) : frequencyRow (cylinder e B) x = 0 := by
  let f (s : Finset (Fin n)) : ℤ := if x ∈ s then 1 else -1
  have flip (s : Finset (Fin n)) (hs : s ∈ cylinder e B) : s ∆ {x} ∈ cylinder e B := by
    have eq : restrict e (s ∆ {x}) = restrict e s := by
      ext i
      simp [mem_symmDiff, missing i]
    exact (mem_cylinder ..).mpr (eq.symm ▸ (mem_cylinder ..).mp hs)
  have eq : (∑ s ∈ cylinder e B, f s) = ∑ s ∈ cylinder e B, -f s := by
    refine sum_bij' (fun s _ => s ∆ {x}) (fun s _ => s ∆ {x}) flip flip ?_ ?_ ?_
    · exact fun _ _ => symmDiff_symmDiff_cancel_right ..
    · exact fun _ _ => symmDiff_symmDiff_cancel_right ..
    · intro s _
      by_cases hx : x ∈ s <;> simp [f, mem_symmDiff, hx]
  rw [sum_neg_distrib] at eq
  change (∑ s ∈ cylinder e B, f s) = 0
  omega

structure Chart (n : ℕ) where
  width : ℕ
  pos : Fin width → Fin n
  pivot : Fin width
  basis : Family (Fin width)
  copies : ℕ
  score : Fin width → ℤ

namespace Chart

def test (c : Chart n) := pointTest c.pivot c.basis
def lift (c : Chart n) := cylinder c.pos c.test

def entry (c : Chart n) (x : Fin n) : ℤ :=
  (2:ℤ)^(n-c.width) * ∑ i, if c.pos i = x then c.score i else 0

theorem lift_stable (c : Chart n) (G : Family (Fin n))
    (h : ∀ g ∈ G, c.pivot ∈ restrict c.pos g → ∃ b ∈ c.basis, b ⊆ restrict c.pos g) :
    StableTest G c.lift := by
  apply stable
  apply pointTest_stable
  intro y hy
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
  exact h _ hg

theorem row_eq (c : Chart n) (hinj : Function.Injective c.pos)
    (hs : ∀ i, frequencyRow c.test i = c.score i) (x : Fin n) :
    frequencyRow c.lift x = c.entry x := by
  by_cases h : ∃ i, c.pos i = x
  · obtain ⟨i,rfl⟩ := h
    have r := inside (⟨c.pos,hinj⟩ : Fin c.width ↪ Fin n) c.test i
    simp only [Function.Embedding.coeFn_mk, hs] at r
    simpa [lift, entry, hinj.eq_iff] using r
  · have hm := not_exists.mp h
    simp [entry, lift, outside c.pos c.test x hm, hm]

end Chart

theorem cylinder_certificate {t : ℕ} (G : Family (Fin n)) (C : Fin t → Chart n)
    (inj : ∀ j a b, (C j).pos a = (C j).pos b → a = b)
    (cover : ∀ j, ∀ g ∈ G, (C j).pivot ∈ restrict (C j).pos g →
      ∃ b ∈ (C j).basis, b ⊆ restrict (C j).pos g)
    (rows : ∀ j i, frequencyRow (C j).test i = (C j).score i)
    (negative : ∀ x, ∑ j, ((C j).copies : ℤ) * (C j).entry x < 0) :
    HasStrictSeparator G ∧ HasDeficientExtension G := by
  have cert : HasStrictSeparator G := by
    refine ⟨t, fun j => (C j).lift, fun j => (C j).copies,
      fun j => (C j).lift_stable G (cover j), ?_⟩
    intro x
    have r (j : Fin t) := (C j).row_eq (fun {a b} => inj j a b) (rows j) x
    simp_rw [r]
    exact negative x
  exact ⟨cert, (deficient_extension_iff_strict_separator G).mpr cert⟩

#print axioms sum_inside
#print axioms inside
#print axioms outside
#print axioms Chart.row_eq
#print axioms cylinder_certificate

end PaperSeven.Lifting.Cylinder
