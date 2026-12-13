import FCDesign.Obstructions
import FCStructure.Bounds

/-!
# Sharp bound for a six-point mixed prefix with three triples

First transport one triple to 012. A table of relabelings then reduces each
pair of additional triples to one of seven representatives. Six are FC.
For the remaining representative we exclude each fourth triple, nine single
four-sets, and every pair among five of the six remaining four-sets.
All table entries are checked against the actual finite sets in the kernel.
-/

namespace FCDesign.Six

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCStructure
open Finset

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private def masks (s : List ℕ) : Blocks := (s.map (decode 6)).toFinset

def base : Blocks := masks [7, 11, 52]

private def normal : List Blocks := [
  masks [7, 11, 13],
  masks [7, 11, 19],
  masks [7, 11, 21],
  masks [7, 11, 28],
  masks [7, 11, 49],
  masks [7, 25, 42],
  masks [7, 11, 52]]

private def moved (p : ℕ) (G : Blocks) : Blocks := G.image (fun s => s.image (label p))

private def tri (i : Fin 20) := decode 6 (byte 0x383432312c2a292625231c1a191615130e0d0b07 i.val)

private def firstMoves : List ℕ := [5517840, 5514000, 5513520, 5513475, 5391120, 5390640, 5390595, 5379120, 5379075, 5378115, 2442000, 2441520, 2441475, 2430000, 2429955, 2428995, 2184240, 2184195, 2183235, 2164035]

private def pairMove (i j : Fin 20) : ℕ :=
  (0x103254103524103542130254130524130542254103254130254310310254310524310542524103524130524310542103542130542310000000103254000000105324105342132054354102354120245013245031345210312054534102534120425013425031435210543012543021543210000000103524105324000000105432345102132504354210245103345120245301435102312504534210425103435120425301543102543120543201000000103542105342105432000000345120345210132540345102245130245310435120435210312540435102425130425310543102543120543210000000130254132054345102345120000000150324150342254013254031354210321054543102543120534012534021534210452013452031453210000000130524354102132504345210150324000000150432254103354120254301453102321504543210534102534120534201452103453120452301000000130542354120354210132540150342150432000000354102254130254310453120453210321540534102534120534210453102452130452310000000254103245013245103345102254013254103354102000000354021354201354012354102354102435102435021435201453102453021453201000000254130245031345120245130254031354120254130354021000000354210354021354120354120345021435120435210354021453120453210000000254310345210245301245310354210254301254310354201354210000000354210354201354210345201345210435210354201354210453210000000310254312054435102435120321054453102453120354012354021354210000000510324510342524013524031534210542013542031543210000000310524534102312504435210543102321504453210354102354120354201510324000000510432524103534120524301542103543120542301000000310542534120534210312540543120543210321540354102354120354210510342510432000000534102524130524310543102542130542310000000524103425013425103435102534012534102534102435102345021345201524013524103534102000000534021534201543102543021543201000000524130425031435120425130534021534120534120435021435120345210524031534120524130534021000000534210534021543120543210000000524310435210425301425310534210534201534210435201435210435210534210524301524310534201534210000000534201534210543210000000542103543012543102543102452013452103453102453102354021354201542013542103543102543102534021534201000000543021543201000000542130543021543120543120452031453120452130453021453120354210542031543120542130543021543120534210543021000000543210000000542310543210543201543210453210452301452310453201453210453210543210542301542310543201543210543210543201543210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (24*(20*i.val+j.val))) &&& 16777215

private def exclusions : List (Blocks × ℕ × ℕ) := [
    (masks [13], 5517840, 10368),
    (masks [14], 5517825, 10368),
    (masks [19], 5517840, 526464),
    (masks [21], 5517840, 2099328),
    (masks [22], 5517825, 2099328),
    (masks [25], 5514000, 2099328),
    (masks [26], 5513985, 2099328),
    (masks [28], 5517840, 268437632),
    (masks [35], 4534800, 526464),
    (masks [37], 4534800, 2099328),
    (masks [38], 4534785, 2099328),
    (masks [41], 4530960, 2099328),
    (masks [42], 4530945, 2099328),
    (masks [44], 4534800, 268437632),
    (masks [49], 5517840, 562949953423488),
    (masks [50], 5517825, 562949953423488),
    (masks [56], 5517840, 76561193665300608),
    (masks [29], 5517840, 4503600164243584),
    (masks [30], 5517825, 4503600164243584),
    (masks [45], 4534800, 4503600164243584),
    (masks [46], 4534785, 4503600164243584),
    (masks [51], 5517840, 6755399441057920),
    (masks [53], 5517840, 13510798882113664),
    (masks [54], 5517825, 13510798882113664),
    (masks [57], 5517840, 148618787703228544),
    (masks [58], 5517825, 148618787703228544),
    (masks [23, 27], 5517840, 4503599769979008),
    (masks [23, 39], 5517840, 4504149391575168),
    (masks [23, 43], 5517840, 4512395728783488),
    (masks [23, 60], 5517840, 1157425104242608256),
    (masks [27, 39], 4534800, 4512395728783488),
    (masks [27, 43], 5517840, 4512395854612608),
    (masks [27, 60], 5517840, 1157425104368437376),
    (masks [39, 43], 4534800, 4503599769979008),
    (masks [39, 60], 4534800, 1157425104242608256),
    (masks [43, 60], 4534800, 1157425104368437376)]

private def partners : Blocks := masks [23, 27, 39, 43, 60]

private theorem first_table : ∀ s : Finset (Fin 6), s.card = 3 →
    ∃ p ∈ firstMoves, (∀ i j, label p i = label p j → i = j) ∧
    s.image (label p) = decode 6 7 := by decide +kernel

private theorem three_table : ∀ s : Finset (Fin 6), s.card = 3 →
    ∃ i : Fin 20, tri i = s := by decide +kernel

private theorem pair_table : ∀ i j : Fin 20,
    tri i ≠ decode 6 7 → tri j ≠ decode 6 7 → tri i ≠ tri j →
    (∀ x y, label (pairMove i j) x = label (pairMove i j) y → x = y) ∧
    moved (pairMove i j) {decode 6 7,tri i,tri j} ∈ normal := by
  intro i
  fin_cases i <;> decide +kernel

private theorem normal_table : ∀ G ∈ normal, G = base ∨
    ∃ f ∈ forbidden, localFamily 6 f ⊆ G := by
  intro G h
  simp only [normal,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem exclusion_table : ∀ e ∈ exclusions, e.2.2 ∈ forbidden ∧
    (∀ x y, label e.2.1 x = label e.2.1 y → x = y) ∧
    localFamily 6 e.2.2 ⊆ moved e.2.1 (base ∪ e.1) := by decide +kernel

private theorem no_more_triples : ∀ s : Finset (Fin 6), s.card = 3 →
    s ∈ base ∨ ∃ e ∈ exclusions, e.1 = {s} := by decide +kernel

private theorem no_more_quads : ∀ s : Finset (Fin 6), s.card = 4 →
    s ∈ insert (decode 6 15) partners ∨ ∃ e ∈ exclusions, e.1 = {s} := by decide +kernel

private theorem no_two_partners : ∀ s ∈ partners, ∀ t ∈ partners, s ≠ t →
    ∃ e ∈ exclusions, e.1 = {s,t} := by decide +kernel


private theorem subset_separator {G H : Blocks} (h : G ⊆ H)
    (hs : HasStrictSeparator H) : HasStrictSeparator G := by
  obtain ⟨t,B,m,st,neg⟩ := hs
  exact ⟨t,B,m,fun i => ⟨(st i).1,fun u hu g hg => (st i).2 u hu g (h hg)⟩,neg⟩

private noncomputable def perm (p : ℕ) (hp : ∀ i j, label p i = label p j → i = j) :
    Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (label p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ => hp _ _,rfl⟩)

private theorem moved_eq (p : ℕ) (hp : ∀ i j, label p i = label p j → i = j)
    (G : Blocks) : relabel (perm p hp) G = moved p G := by
  rw [relabel, Finset.map_eq_image, moved]
  apply Finset.image_congr
  intro s _
  change s.map (perm p hp).toEmbedding = s.image (label p)
  rw [Finset.map_eq_image]
  rfl

private theorem moved_separator (p : ℕ) (hp : ∀ i j, label p i = label p j → i = j)
    {G : Blocks} (hs : HasStrictSeparator G) : HasStrictSeparator (moved p G) := by
  rw [← moved_eq p hp]
  exact relabel_separator _ hs

private theorem normal_eq {G : Blocks} (hs : HasStrictSeparator G)
    (hg : G ∈ normal) : G = base := by
  rcases normal_table _ hg with e | ⟨f,hf,sub⟩
  · exact e
  · exact (forbidden_complete f hf (subset_separator sub hs)).elim

/-- Every non-FC three-triple family on six points is a relabeling of
012, 013 and 245. The vertices need not all be used in the hypotheses. -/
theorem triple_orbit {T : Blocks} (ht : ∀ s ∈ T, s.card = 3)
    (hc : T.card = 3) (hs : HasStrictSeparator T) :
    ∃ e : Equiv.Perm (Fin 6), relabel e T = base := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  obtain ⟨p,_,hp,ha⟩ := first_table a (ht a (by simp))
  let F (s : Finset (Fin 6)) := s.image (label p)
  have inj : Function.Injective F := by
    have eq : F = (perm p hp).finsetCongr := by
      funext s
      change s.image (label p) = s.map (perm p hp).toEmbedding
      rw [Finset.map_eq_image]
      rfl
    rw [eq]
    exact (perm p hp).finsetCongr.injective
  change F a = decode 6 7 at ha
  have preserve (s : Finset (Fin 6)) : (F s).card = s.card :=
    Finset.card_image_of_injective s (fun _ _ => hp _ _)
  obtain ⟨i,hi⟩ := three_table (F b) ((preserve b).trans (ht b (by simp)))
  obtain ⟨j,hj⟩ := three_table (F c) ((preserve c).trans (ht c (by simp)))
  have h1 : tri i ≠ decode 6 7 := by rw [hi,← ha]; exact inj.ne hab.symm
  have h2 : tri j ≠ decode 6 7 := by rw [hj,← ha]; exact inj.ne hac.symm
  have h3 : tri i ≠ tri j := by rw [hi,hj]; exact inj.ne hbc
  obtain ⟨hq,hq'⟩ := pair_table i j h1 h2 h3
  have orig : relabel (perm p hp) {a,b,c} = {decode 6 7,tri i,tri j} := by
    rw [moved_eq, moved, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    change ({F a,F b,F c} : Blocks) = _
    rw [ha,hi,hj]
  refine ⟨(perm p hp).trans (perm (pairMove i j) hq),?_⟩
  rw [← relabel_trans,orig,moved_eq]
  apply normal_eq _ hq'
  exact moved_separator _ hq (orig ▸ relabel_separator (perm p hp) hs)

private theorem excludes {H : Blocks} (hs : HasStrictSeparator H) (hb : base ⊆ H)
    (e : Blocks × ℕ × ℕ) (he : e ∈ exclusions) : ¬ e.1 ⊆ H := by
  intro hw
  obtain ⟨hf,hp,sub⟩ := exclusion_table e he
  apply forbidden_complete _ hf
  exact subset_separator sub (moved_separator _ hp (subset_separator (union_subset hb hw) hs))

private theorem base_bounds {T Q : Blocks}
    (ht : ∀ s ∈ T, s.card = 3) (hq : FourUniform Q)
    (hb : base ⊆ T) (hs : HasStrictSeparator (T ∪ Q)) :
    T.card ≤ 3 ∧ Q.card ≤ 2 := by
  have no := excludes hs (hb.trans subset_union_left)
  have left : T ⊆ base := by
    intro s h
    rcases no_more_triples s (ht s h) with h' | ⟨e,he,eq⟩
    · exact h'
    · apply False.elim
      apply no e he
      rw [eq,singleton_subset_iff]
      exact mem_union_left _ h
  have right : Q.erase (decode 6 15) ⊆ partners := by
    intro s h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    rcases no_more_quads s (hq s mem) with h' | ⟨e,he,eq⟩
    · exact (mem_insert.mp h').resolve_left ne
    · apply False.elim
      apply no e he
      rw [eq,singleton_subset_iff]
      exact mem_union_right _ mem
  have bound : (Q.erase (decode 6 15)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs' t ht'
    by_contra ne
    obtain ⟨e,he,eq⟩ := no_two_partners s (right hs') t (right ht') ne
    apply no e he
    rw [eq,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_right _ (mem_of_mem_erase hs'),mem_union_right _ (mem_of_mem_erase ht')⟩
  have b : base.card = 3 := by decide +kernel
  have q := Finset.card_le_card left
  have t := Finset.pred_card_le_card_erase (s := Q) (a := decode 6 15)
  omega

/-- Three triples are the largest possible slope on six points. At that
slope the two internal four-sets of the six-point construction are optimal. -/
theorem six_prefix_bound {T Q : Blocks} (ht : ∀ s ∈ T, s.card = 3)
    (hq : FourUniform Q) (hn : PoonenNonFC (T ∪ Q)) (hc : 3 ≤ T.card) :
    T.card = 3 ∧ Q.card ≤ 2 := by
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq hc
  have hs := (poonen_nonFC_iff_strict_separator _).mp hn
  obtain ⟨e,he⟩ := triple_orbit (T := S) (fun s h => ht _ (sub h)) card
    (subset_separator (sub.trans subset_union_left) hs)
  have hb : base ⊆ relabel e T := by
    rw [← he]
    exact map_subset_map.mpr sub
  have st : HasStrictSeparator (relabel e T ∪ relabel e Q) := by
    simpa only [relabel,Finset.map_union] using relabel_separator e hs
  have pre {G : Blocks} {k : ℕ} (h : ∀ s ∈ G, s.card = k) :
      ∀ s ∈ relabel e G, s.card = k := by
    intro s h'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h'
    change (u.map e.toEmbedding).card = k
    rw [card_map,h _ hu]
  have b := base_bounds (pre ht) (pre hq) hb st
  simp only [relabel,card_map] at b
  omega

/-- The best possible number of added blocks for the entire class of six-point
mixed prefixes, including prefixes with fewer triples, once the tail has at
least four points. This is an extremum of the construction only. -/
theorem exact_six_profile (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {r : ℕ | ∃ T Q : Blocks, (∀ s ∈ T, s.card = 3) ∧ FourUniform Q ∧
      PoonenNonFC (T ∪ Q) ∧ r = T.card * n + Q.card} (3*n+2) := by
  constructor
  · let Q := masks [15,23]
    have h : PoonenNonFC (base ∪ Q) := by
      apply strict_multiplier_excludes_poonen_weight _ (cutTest _) ![29,29,22,10,9,8]
        (cut_stable _)
      decide +kernel
    refine ⟨base,Q,by decide +kernel,by unfold FourUniform; decide +kernel,h,?_⟩
    rw [show base.card = 3 by decide +kernel,show Q.card = 2 by decide +kernel]
  · intro r hr
    obtain ⟨T,Q,ht,hq,hf,rfl⟩ := hr
    by_cases hc : 3 ≤ T.card
    · obtain ⟨he,hle⟩ := six_prefix_bound ht hq hf hc
      rw [he]
      omega
    · have bound : Q.card ≤ 6 := by
        by_contra! bad
        have sep := subset_separator (show Q ⊆ T ∪ Q from subset_union_right)
          ((poonen_nonFC_iff_strict_separator _).mp hf)
        exact (fc_four_forcing_threshold 6 7).mp fcFour_six.le Q hq bad
          ((deficient_extension_iff_strict_separator _).mpr sep)
      have t : T.card ≤ 2 := by omega
      have step := Nat.mul_le_mul_right n t
      omega

end FCDesign.Six
