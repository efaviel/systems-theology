import FCExact.PackedSmall
import FCExact.SmallDegree
import FCExact.Consequences
import FCSeedEight.Fast
import FCSeedEight.Reduction

/-! Certificates for marked augmentations on eight points with seven or eight blocks. -/

namespace ThreeProblems.FCExact.SmallCoverage

open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSeedEight
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def words58 : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w => w % (2^58) :: words58 n (w >>> 58)
def accepts (pages : Packed.Pages) (m d : Nat) (base : List Nat) (u w : Nat) : Bool :=
  let src := Fast.bits base ||| Fast.lifted u
  let j := (w >>> 2) % 16384
  let sw := w >>> 16
  if w%4 = 0 then Seven.positive[j]?.any (Fast.inSource src sw)
  else if w%4 = 1 then Eight.positive[j]?.any (Fast.inSource src sw)
  else if w%4 = 2 then (Packed.get pages j).any fun x =>
    let r := Packed.row m x
    decide r.Nodup && Fast.inSource src sw r
  else SmallDegree.boundTest src m d ⟨j%16,Nat.mod_lt _ (by decide)⟩

theorem widths {as : Array (List Nat)} {limit : Nat}
    (check : as.toList.all (fun a => a.all (fun b => decide (b < limit)))) :
    ∀ a ∈ as, ∀ b ∈ a, b < limit := by
  intro a ha b hb
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check a (by simpa using ha)) b hb)

private theorem width7 : ∀ r ∈ Seven.positive, ∀ a ∈ r, a < 128 := widths (by decide +kernel)
private theorem width8 : ∀ r ∈ Eight.positive, ∀ a ∈ r, a < 256 := widths (by decide +kernel)

private theorem some_hit {α : Type} {v : Option α} {p : α → Bool} (h : v.any p = true) :
    ∃ x, v = some x ∧ p x = true := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

theorem accepts_sound_at {pages : Packed.Pages} {m d u w : Nat} {base : List Nat}
    (b7 : w%4=0 → ∀ r, Seven.positive[(w >>> 2)%16384]? = some r →
      ¬ HasDeficientExtension (unpack 7 r))
    (b8 : w%4=1 → ∀ r, Eight.positive[(w >>> 2)%16384]? = some r →
      ¬ HasDeficientExtension (unpack 8 r))
    (H : Family (Fin 8)) (size : H.card = m) (bad : HasDeficientExtension H)
    (low : ∀ v, d ≤ vertexDegree H v) (high : ∀ v, vertexDegree H v ≤ 4*m-7*d)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (marks : ∀ i, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (yes : accepts pages m d base u w) : Covered H (Packed.rows m pages).toList := by
  unfold accepts at yes
  by_cases h0 : w%4=0
  · rw [ite_eq_left h0] at yes
    obtain ⟨r,hr,hit⟩ := some_hit yes
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,inside⟩ := Fast.hit old marks (fun a ha => (width7 r mem a ha).trans (by decide)) hit
    exact False.elim (lift_positive (width7 r mem) (b7 h0 r hr) (deficient_subset inside (deficient_rename e bad)))
  rw [ite_eq_right h0] at yes
  by_cases h1 : w%4=1
  · rw [ite_eq_left h1] at yes
    obtain ⟨r,hr,hit⟩ := some_hit yes
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,inside⟩ := Fast.hit old marks (width8 r mem) hit
    exact False.elim (b8 h1 r hr (deficient_subset inside (deficient_rename e bad)))
  rw [ite_eq_right h1] at yes
  by_cases h2 : w%4=2
  · rw [ite_eq_left h2] at yes
    obtain ⟨x,hr,hit⟩ := some_hit yes
    obtain ⟨nd,hits⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨e,inside⟩ := Fast.hit old marks (Packed.bounds m x) hits
    refine ⟨_,Packed.get_mem hr m,e,(Finset.eq_of_subset_of_card_le inside ?_).symm⟩
    rw [rename, Finset.card_map,size,Packed.family_card (of_decide_eq_true nd)]
  · rw [ite_eq_right h2] at yes
    exact False.elim (SmallDegree.boundTest_false size low high (fun b h => Fast.supply old marks h) _ yes)

theorem accepts_sound {pages : Packed.Pages} {m d u w : Nat} {base : List Nat} (b7 : Bad7) (b8 : Bad8)
    (H : Family (Fin 8)) (size : H.card = m) (bad : HasDeficientExtension H)
    (low : ∀ v, d ≤ vertexDegree H v) (high : ∀ v, vertexDegree H v ≤ 4*m-7*d)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (marks : ∀ i, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (yes : accepts pages m d base u w) : Covered H (Packed.rows m pages).toList :=
  accepts_sound_at (fun _ r hr => b7 r (Array.mem_of_getElem? hr))
    (fun _ r hr => b8 r (Array.mem_of_getElem? hr)) H size bad low high old marks yes

def Row (m d : Nat) (pages : Packed.Pages) (base : List Nat) : Prop :=
  ∀ H : Family (Fin 8), H.card = m → HasDeficientExtension H →
    (∀ v, d ≤ vertexDegree H v) → (∀ v, vertexDegree H v ≤ 4*m-7*d) →
    (∀ b ∈ base, maskSet 8 b ∈ H) → ∀ L : List Nat, L.Sublist (List.range 35) →
    L.length = d → (∀ i ∈ L, maskSet 8 (vertex pool i) ∈ H) → Covered H (Packed.rows m pages).toList

theorem checked_row {pages : Packed.Pages} {m d : Nat} {base : List Nat} (t : Table)
    (b7 : Bad7) (b8 : Bad8) (yes : t.cells.toList.all (genericCheckCell (accepts pages m d base)))
    (scan : FCSeedEight.scan t d 0 [0]) : Row m d pages base := by
  intro H size bad lo hi old L hL hlen hmarks
  by_contra hn
  exact scan_covered t d _ yes scan (fun i => maskSet 8 (vertex pool i) ∈ H)
    (fun _ _ hw present => hn (accepts_sound b7 b8 H size bad lo hi old present hw)) L hL hlen hmarks

theorem checked_empty {pages : Packed.Pages} {m w : Nat} {base : List Nat} (b7 : Bad7) (b8 : Bad8)
    (yes : accepts pages m 0 base 0 w) : Row m 0 pages base := by
  intro H size bad lo hi old L hL hlen hmarks
  exact accepts_sound b7 b8 H size bad lo hi old (by intro i h; simp at h) yes

def Good (m k : Nat) (pages : Packed.Pages) (floor : Array (List Nat)) : Prop :=
  ∀ b ∈ floor, (∀ a ∈ b, a<128) ∧ Row m (m-k) pages b

theorem degree_rename {H : Family (Fin 8)} (e : Equiv.Perm (Fin 8)) (v : Fin 8) :
    vertexDegree (rename e H) v = vertexDegree H (e.symm v) := by
  simp [vertexDegree,rename,Finset.filter_map,Function.comp_def]

theorem reduce_degree {m k : Nat} {pages : Packed.Pages} (old : Array (List Nat))
    (base : Covers 7 k old.toList) (ext : Good m k pages old)
    (H : Family (Fin 8)) (hu : FourUniform H) (hs : H.card = m) (bad : HasDeficientExtension H)
    (x : Fin 8) (minim : ∀ v, vertexDegree H x ≤ vertexDegree H v) (hdeg : k+vertexDegree H x=m) :
    Covered H (Packed.rows m pages).toList := by
  obtain ⟨count,uniform,deficient⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  obtain ⟨b,hb,e,he⟩ := base _ (uniform hu) (show (deleteVertexFamily x H).card=k by omega)
    ((deficient_extension_iff_strict_separator _).mpr (deficient ((deficient_extension_iff_strict_separator _).mp bad)))
  obtain ⟨T,hcard,triples,hrestore⟩ := normalized_augmentation x H hu (unpack 7 b) e he
  obtain ⟨L,hL,hl,hm⟩ := choose_indices pool pool_full triples (B:=unpack 7 b)
  obtain ⟨bounds,cover⟩ := ext b (by simpa using hb)
  let f := liftLabels x e
  have eq : rename f H = restore (unpack 7 b) T := hrestore
  have oldcard : (restore (unpack 7 b) T).card = m := by rw [←eq,rename,Finset.card_map,hs]
  have l : ∀ v, m-k ≤ vertexDegree (restore (unpack 7 b) T) v := by
    intro v
    rw [←eq, degree_rename]
    exact (by omega : m-k = vertexDegree H x) ▸ minim _
  have upp : ∀ v, vertexDegree (restore (unpack 7 b) T) v ≤ 4*m-7*(m-k) := by
    intro v
    rw [←eq, degree_rename]
    exact SmallDegree.upper_degree hu hs (fun j => by have := minim j; omega) _
  obtain ⟨row,hr,g,hg⟩ := cover _ oldcard (eq ▸ deficient_rename f bad) l upp
    (fun _ hg => old_in_restore bounds _ hg) L hL (by omega) hm
  exact ⟨row,hr,f.trans g,by rw [← rename_trans,eq,hg]⟩

structure BaseResult (m d : Nat) (pages : Packed.Pages) where
  base : List Nat
  replay : Bad7 → Bad8 → Row m d pages base

theorem complete_layer {m k : Nat} {pages : Packed.Pages} (old : Array (List Nat))
    (results : List (BaseResult m (m-k) pages))
    (same : old.toList = results.map BaseResult.base)
    (limits : old.toList.all (fun r => r.all (fun a => decide (a<128))))
    (b7 : Bad7) (b8 : Bad8) : Good m k pages old := by
  intro b hb
  have h := (show b ∈ old.toList by simpa using hb)
  rw [same] at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact ⟨widths limits _ hb,r.replay b7 b8⟩
end ThreeProblems.FCExact.SmallCoverage



