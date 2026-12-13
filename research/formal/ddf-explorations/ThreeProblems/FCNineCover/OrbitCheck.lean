import FCNineCover.DoubleData

/-! # Reflection of the shared-core actions and pair transports -/

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact.Catalogue

def masksOK (A : List Nat) : Bool := decide A.Nodup && A.all (fun a => decide (a<128))

theorem masksOK_good {A : List Nat} (h : masksOK A) : Good 7 A := by
  obtain ⟨nd,sm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true nd,fun a ha => of_decide_eq_true (List.all_eq_true.mp sm a ha)⟩

def checkImages (Y : List Nat) (os : Array (List Nat)) (g : Array Nat) (codes : Nat) : Bool :=
  (List.range g.size).all fun j =>
    (os[(codes >>> (9*j))%512]?).any fun X => matchesRow 7 (g[j]?.getD 0) Y X true

theorem checked_image {Y : List Nat} {os : Array (List Nat)} {g : Array Nat} {codes p : Nat}
    (h : checkImages Y os g codes) (member : p∈g) (hv : valid 7 p) :
    ∃ i : Fin os.size, rename (permutation hv) (unpack 7 Y) = unpack 7 os[i] := by
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp member
  have test := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [Array.getElem?_eq_getElem hj,Option.getD_some] at test
  cases choice : os[(codes >>> (9*j))%512]? with
  | none => simp [choice] at test
  | some X =>
    rw [choice] at test
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp choice
    exact ⟨⟨_,bound⟩,matches_equal hv test⟩

def checkStabilizer (C Y : List Nat) (ps : Array Nat) : Bool :=
  ps.toList.all fun p => valid 7 p && matchesRow 7 p C C true && matchesRow 7 p Y Y true

theorem fixes {C Y : List Nat} {ps : Array Nat} (h : checkStabilizer C Y ps)
    {p : Nat} (hm : p∈ps) :
    ∃ hv : valid 7 p, rename (permutation hv) (unpack 7 C) = unpack 7 C ∧
      rename (permutation hv) (unpack 7 Y) = unpack 7 Y := by
  have z:=List.all_eq_true.mp h p (by simpa using hm)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨v,matches_equal v c,matches_equal v b⟩

def identity7 : Nat := 0x6543210

def checkTransport (m : Nat) (X : List Nat) (ps : Array Nat) (w : Nat) : Bool :=
  let k:=(w-1)%8192
  let p:=(w-1)/8192
  decide (0<w) && decide (k<7955) && (pairAt k).any fun z =>
    decide (z.1=m) && if p=identity7 then decide (z.2=X) else
      ps.contains p && matchesRow 7 p X z.2 true

theorem transport_of_check {m w : Nat} {C Y X : List Nat} {ps : Array Nat}
    (stab : checkStabilizer C Y ps) (h : checkTransport m X ps w) :
    ∃ k < 7955, ∃ Z : List Nat, pairAt k = some (m,Z) ∧ ∃ e : Equiv.Perm (Fin 7),
      rename e (unpack 7 C) = unpack 7 C ∧ rename e (unpack 7 Y) = unpack 7 Y ∧
      rename e (unpack 7 X) = unpack 7 Z := by
  let k:=(w-1)%8192
  let p:=(w-1)/8192
  obtain ⟨bounds,test⟩ := Bool.and_eq_true_iff.mp h
  have hk : k<7955 := of_decide_eq_true (Bool.and_eq_true_iff.mp bounds).2
  change (pairAt k).any _ = true at test
  cases entry : pairAt k with
  | none => simp [entry] at test
  | some z =>
    rw [entry] at test
    obtain ⟨label,rest⟩ := Bool.and_eq_true_iff.mp test
    have eqn : z.1=m := of_decide_eq_true label
    refine ⟨k,hk,z.2,by simpa only [← eqn,Prod.mk.eta] using entry,?_⟩
    split at rest
    · refine ⟨Equiv.refl _,rename_refl _,rename_refl _,?_⟩
      rw [rename_refl,of_decide_eq_true rest]
    · obtain ⟨mem,hit⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨hv,hc,hy⟩ := fixes stab (p:=p) (by simpa using mem)
      exact ⟨permutation hv,hc,hy,matches_equal hv hit⟩

end ThreeProblems.FCNineCover.Double
