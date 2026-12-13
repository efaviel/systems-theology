import FCCorePerm.Check

/-! Every seven-point permutation occurs in its two-point prefix of the lexicographic enumeration. -/

namespace ThreeProblems.FCCorePerm

open ThreeProblems.FCNineCover.Double ThreeProblems.FCExact.Catalogue

def words : Nat → List Nat → List Nat
  | 0, _ => [0]
  | n+1, available => available.flatMap fun x =>
    (words n (available.erase x)).map fun rest => x+16*rest

private theorem word_mem (ds available : List Nat) (hp : ds.Perm available) :
    pack ds ∈ words ds.length available := by
  induction ds generalizing available with
  | nil => simp [pack,words]
  | cons x xs ih =>
    have hx : x∈available := hp.mem_iff.mp (by simp)
    have tail := (List.perm_cons x).mp (hp.trans (List.perm_cons_erase hx))
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨pack xs,ih _ tail,rfl⟩⟩

def window (x y : Nat) : List Nat :=
  let slot := 6*x + (if y<x then y else y-1)
  (((groups[9]?.getD #[]).toList.drop (120*slot)).take 120)

def expected (x y : Nat) : List Nat :=
  (words 5 (((List.range 7).erase x).erase y)).map fun w => x+16*(y+16*w)

def windowOK (x y : Nat) : Bool := if x=y then true else window x y == expected x y

theorem empty_contains_of_windows (cert : ∀ x y : Fin 7, windowOK x.val y.val)
    (p : Equiv.Perm (Fin 7)) :
    ∃ w∈groups[9]?.getD #[], ∃ hv : valid 7 w, permutation hv=p := by
  refine ⟨pack (digits p),Array.mem_toList_iff.mp ?_,valid_digits p,permutation_digits p⟩
  have all := word_mem _ _ (digits_perm p)
  have len : (digits p).length = 7 := List.length_ofFn
  rw [len] at all
  change pack (digits p) ∈ (List.range 7).flatMap (fun x =>
    (words 6 ((List.range 7).erase x)).map (fun v => x+16*v)) at all
  obtain ⟨x,hx,base⟩ := List.mem_flatMap.mp all
  obtain ⟨v,hv,ew⟩ := List.mem_map.mp base
  change v ∈ ((List.range 7).erase x).flatMap (fun y =>
    (words 5 (((List.range 7).erase x).erase y)).map (fun w => y+16*w)) at hv
  obtain ⟨y,hy,sub⟩ := List.mem_flatMap.mp hv
  obtain ⟨w,hw,ev⟩ := List.mem_map.mp sub
  have different : x ≠ y := by
    rintro rfl
    exact List.nodup_range.not_mem_erase hy
  have ok := cert ⟨x,List.mem_range.mp hx⟩ ⟨y,List.mem_range.mp (List.mem_of_mem_erase hy)⟩
  change windowOK x y at ok
  rw [windowOK,ite_eq_right different] at ok
  have inWindow : pack (digits p) ∈ window x y := by
    rw [eq_of_beq ok,←ew,←ev]
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  exact List.mem_of_mem_drop (List.mem_of_mem_take inWindow)

end ThreeProblems.FCCorePerm
