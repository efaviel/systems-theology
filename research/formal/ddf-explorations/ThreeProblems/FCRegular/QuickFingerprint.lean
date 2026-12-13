import FCRegular.Columns

/-! Check the block-incidence fingerprint using precomputed incidence columns. -/

namespace ThreeProblems.FCRegular.Columns

open ThreeProblems.FCRegular.Triangle ThreeProblems.FCRegular.Fingerprint

set_option maxHeartbeats 1800000

def fastTag (w : ℕ) (i j : Fin 9) (u : Fin 10) :=
  mix (2*(9*degree w i.castSucc u+pair w i.castSucc u j.castSucc)+(if u.val=j.val then 1 else 0))

def fastWeight (w : ℕ) (i j : Fin 9) (m : ℕ) :=
  mix (∑ u : Fin 10, if m.testBit u then fastTag w i j u else 0)

def fastKey (s : List ℕ) (w : ℕ) (i j : Fin 9) :=
  (mix (1024+degree w i.castSucc j.castSucc) + (∑ u : Fin 10, fastTag w i j u) +
    (s.map (fun m => if m.testBit i then 0 else fastWeight w i j m)).sum +
    2*(modulus-mix 0))%modulus

theorem fastKey_eq {s : List ℕ} {w : ℕ} (h : observed s w = true) (i j : Fin 9) :
    fastKey s w i j = rawKey s i j := by
  simp only [fastKey,fastWeight,fastTag,degree_eq h,pair_eq h,Fin.val_castSucc,
    rawKey,rawWeight,rawTag]

def quickCheck (enc : ℕ → ℕ) (r : Row) (w : ℕ) : Bool :=
  (decide r.blocks.Nodup && r.blocks.all (fun a => decide (a < 512))) &&
  observed r.blocks w &&
    points.all fun i => points.all fun j => decide (i = j) ||
      decide (enc (fastKey r.blocks w i j) = cell r i j)

theorem quick_sound {enc : ℕ → ℕ} {r : Row} {w : ℕ} (h : quickCheck enc r w = true) :
    maskCheck enc r = true := by
  simp only [quickCheck,Bool.and_eq_true] at h
  simp only [maskCheck,Bool.and_eq_true]
  exact ⟨h.1.1,by simpa only [fastKey_eq h.1.2] using h.2⟩

def batch (enc : ℕ → ℕ) : List Row → List ℕ → Bool
  | [],[] => true
  | r::rs,w::ws => quickCheck enc r w && batch enc rs ws
  | _,_ => false

theorem batch_sound {enc : ℕ → ℕ} (rs : List Row) (ws : List ℕ) (h : batch enc rs ws = true) :
    rs.all (maskCheck enc) = true := by
  induction rs generalizing ws with
  | nil => rfl
  | cons r rs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [batch,Bool.and_eq_true] at h
      simp only [List.all_cons,Bool.and_eq_true]
      exact ⟨quick_sound h.1,ih ws h.2⟩

end ThreeProblems.FCRegular.Columns
