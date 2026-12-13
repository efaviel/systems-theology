import DeckFour.FiveOp
import DeckPaths.FiveProjection
import Mathlib.Data.Nat.Bits

/-! The five-card weight can be read from the ten possible forward incidences
in a linear extension. All 1024 lookup entries are checked by the kernel. -/

namespace ThreeProblems.FiveLookup

open DeckPaths.FiveProjection
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

private def weights : FiveRows.WordTree := (.node (.node (.node (.node (.node (.node (.leaf 0x12490f5306f504110641041d041d020b10250d4104e3020b041d020b020b0005) (.leaf 0x1521122b09cd06e9091906f506f504e3122b0f4706e90411062304110411020b)) (.node (.leaf 0x1719142309cd06e9091906f50623041114f5121107bb04e306f504e30411020b) (.leaf 0x2321202b15d512f1152112fd122b1019202b1d4712f11019122b10190f470d41))) (.node (.node (.leaf 0x155711650a0306230919062306f5041113330f5307f1041d06f5041104e3020b) (.leaf 0x215f1d6d160b122b1521122b12fd10191e691a8913270f53122b0f4710190d41)) (.node (.leaf 0x23571f65160b122b1521122b122b0f4721331d5313f9102512fd101910190d41) (.leaf 0x40993ca7334d2f6d32632f6d2f6d2c893da339c330692c952f6d2c892c8929b1)))) (.node (.node (.node (.leaf 0x1485117709190623087d06410641041d12490f5306f504110641041d041d020b) (.leaf 0x208d1d7f1521122b14851249124910251d7f1a89122b0f4711770f530f530d41)) (.node (.leaf 0x22851f771521122b1485124911770f5320491d5312fd1019124910250f530d41) (.leaf 0x3fc73cb932632f6d31c72f8b2eb92c953cb939c32f6d2c892eb92c952bc329b1))) (.node (.node (.leaf 0x20c31cb9155711651485117712490f531e871a9513330f5312490f5310250d41) (.leaf 0x3e0539fb32992ea731c72eb92f8b2c953af737052fa32bc32eb92bc32c9529b1)) (.node (.leaf 0x3ffd3bf332992ea731c72eb92eb92bc33dc139cf30752c952f8b2c952c9529b1) (.leaf 0x76837279691f652d684d653f653f624973756f8366296249653f624962495f65))))) (.node (.node (.node (.node (.leaf 0x20491d5312fd1019124910250f530d4114f5121107bb04e306f504e30411020b) (.leaf 0x2519222317cd14e9171914f51423121117cd14e90a9307bb09cd07bb06e904e3)) (.node (.leaf 0x25792283160b13271557133311650f531a2517410ac907f10a0307f10623041d) (.leaf 0x33793083240b2127235721331f651d53262d234916d113f9160b13f9122b1025))) (.node (.node (.leaf 0x23571f65160b122b1521122b122b0f47180314230ac906f509cd06e906e90411) (.leaf 0x31572d65240b202b2321202b202b1d47240b202b16d112fd15d512f112f11019)) (.node (.leaf 0x31b72dc522491e69215f1e691d6d1a892663228317071333160b1327122b0f53) (.leaf 0x50f14cff41833da340993da33ca739c343a53fc534493075334d30692f6d2c95)))) (.node (.node (.node (.leaf 0x22851f771521122b1485124911770f531719142309cd06e9091906f506230411) (.leaf 0x30852d772321202b228520491f771d532321202b15d512f1152112fd122b1019)) (.node (.leaf 0x30e52dd7215f1e6920c31e871cb91a9525792283160b13271557133311650f53) (.leaf 0x501f4d1140993da33ffd3dc13bf339cf42bb3fc5334d3069329930752ea72c95))) (.node (.node (.leaf 0x2ec32ab9215f1d6d208d1d7f1d7f1a8923571f65160b122b1521122b122b0f47) (.leaf 0x4dfd49f340993ca73fc73cb93cb939c340993ca7334d2f6d32632f6d2f6d2c89)) (.node (.leaf 0x4e5d4a533ed73ae53e053af739fb370542f13eff33832fa332992fa32ea72bc3) (.leaf 0x86db82d1775573637683737572796f83797775856a096629691f6629652d6249)))))) (.node (.node (.node (.node (.node (.leaf 0x1e871a9513330f5312490f5310250d4113330f5307f1041d06f5041104e3020b) (.leaf 0x23571f65180314231719142314f51211160b122b0ac906f509cd06e907bb04e3)) (.node (.leaf 0x23571f65160b122b1521122b122b0f47180314230ac906f509cd06e906e90411) (.leaf 0x31572d65240b202b2321202b202b1d47240b202b16d112fd15d512f112f11019))) (.node (.node (.leaf 0x21d11cb9167d11771557116513330f53167d11770b3b06410a03062307f1041d) (.leaf 0x2fd12ab9247d1f7723571f6521331d5322851d7f17431249160b122b13f91025)) (.node (.leaf 0x2fd12ab922851d7f215f1d6d1e691a89247d1f7717431249160b122b13270f53) (.leaf 0x4f0b49f341bf3cb940993ca73da339c341bf3cb934852f8b334d2f6d30692c95)))) (.node (.node (.node (.leaf 0x20c31cb9155711651485117712490f53155711650a0306230919062306f50411) (.leaf 0x2ec32ab923571f6522851f7720491d53215f1d6d160b122b1521122b12fd1019)) (.node (.leaf 0x2ec32ab9215f1d6d208d1d7f1d7f1a8923571f65160b122b1521122b122b0f47) (.leaf 0x4dfd49f340993ca73fc73cb93cb939c340993ca7334d2f6d32632f6d2f6d2c89))) (.node (.node (.leaf 0x2d3d280d21d11cb920c31cb91e871a9521d11cb9167d11771557116513330f53) (.leaf 0x4c774747410b3bf33ffd3bf33dc139cf3f1339fb33bf2eb932992ea730752c95)) (.node (.leaf 0x4c7747473f1339fb3e0539fb3af73705410b3bf333bf2eb932992ea72fa32bc3) (.leaf 0x84f57fc5779172797683727973756f83779172796a45653f691f652d66296249))))) (.node (.node (.node (.node (.leaf 0x3dc139cf30752c952f8b2c952c9529b121331d5313f9102512fd101910190d41) (.leaf 0x45af41bd38633483377934833483319f2603222318c914f517cd14e914e91211)) (.node (.leaf 0x42f13eff33832fa332992fa32ea72bc32663228317071333160b1327122b0f53) (.leaf 0x540f501d44a140c143b740c13fc53ce13463308325072133240b2127202b1d53))) (.node (.node (.leaf 0x410b3bf333bf2eb932992ea72fa32bc3247d1f7717431249160b122b13270f53) (.leaf 0x52294d1144dd3fd743b73fc540c13ce1327d2d7725432049240b202b21271d53)) (.node (.leaf 0x4f6b4a533ffd3af73ed73ae53ae5370532dd2dd723811e8722491e691e691a95) (.leaf 0x71c36cab62555d4f612f5d3d5d3d595d52174d1142bb3dc141833da33da339cf)))) (.node (.node (.node (.leaf 0x3ffd3bf332992ea731c72eb92eb92bc323571f65160b122b1521122b122b0f47) (.leaf 0x511b4d1143b73fc542e53fd73fd73ce131572d65240b202b2321202b202b1d47)) (.node (.leaf 0x4e5d4a533ed73ae53e053af739fb370531b72dc522491e69215f1e691d6d1a89) (.leaf 0x70b56cab612f5d3d605d5d4f5c53595d50f14cff41833da340993da33ca739c3))) (.node (.node (.leaf 0x4c7747473f1339fb3e0539fb3af737052fd12ab922851d7f215f1d6d1e691a89) (.leaf 0x6ecf699f616b5c53605d5c535d4f595d4f0b49f341bf3cb940993ca73da339c3)) (.node (.leaf 0x6c1166e15c8b57735b7d5773577353814f6b4a533ffd3af73ed73ae53ae53705) (.leaf 0xa7ada27d9827930f9719930f930f8f1d87e982d1787b73757755736373636f83)))))))

def lookup (z : ℕ) : ℕ :=
  (((weights.word (z/16)) >>> (16*(z%16))) % 65536)^3

def pattern (q : Fin 5 → Fin 5 → Bool) : ℕ :=
  Nat.bit (q 0 1) (Nat.bit (q 0 2) (Nat.bit (q 1 2) (Nat.bit (q 0 3) (Nat.bit (q 1 3) (Nat.bit (q 2 3) (Nat.bit (q 0 4) (Nat.bit (q 1 4) (Nat.bit (q 2 4) (Nat.bit (q 3 4) (0))))))))))

def decoded (z : ℕ) (i j : Fin 5) : Bool :=
  decide (i < j) && z.testBit (j.val*(j.val-1)/2+i.val)

private theorem pattern_lt (q : Fin 5 → Fin 5 → Bool) : pattern q < 1024 := by
  have b (x : Bool) (n : ℕ) : Nat.bit x n ≤ 2*n+1 := by cases x <;> simp [Nat.bit]
  unfold pattern
  let u9 := Nat.bit (q 3 4) (0)
  let u8 := Nat.bit (q 2 4) u9
  let u7 := Nat.bit (q 1 4) u8
  let u6 := Nat.bit (q 0 4) u7
  let u5 := Nat.bit (q 2 3) u6
  let u4 := Nat.bit (q 1 3) u5
  let u3 := Nat.bit (q 0 3) u4
  let u2 := Nat.bit (q 1 2) u3
  let u1 := Nat.bit (q 0 2) u2
  let u0 := Nat.bit (q 0 1) u1
  have h0 : u0 ≤ 2*u1+1 := b _ _
  have h1 : u1 ≤ 2*u2+1 := b _ _
  have h2 : u2 ≤ 2*u3+1 := b _ _
  have h3 : u3 ≤ 2*u4+1 := b _ _
  have h4 : u4 ≤ 2*u5+1 := b _ _
  have h5 : u5 ≤ 2*u6+1 := b _ _
  have h6 : u6 ≤ 2*u7+1 := b _ _
  have h7 : u7 ≤ 2*u8+1 := b _ _
  have h8 : u8 ≤ 2*u9+1 := b _ _
  have h9 : u9 ≤ 2*0+1 := b _ _
  change u0 < 1024
  omega

private theorem read_pattern (q : Fin 5 → Fin 5 → Bool)
    (tri : ∀ i j, j ≤ i → q i j = false) : decoded (pattern q) = q := by
  funext i j
  by_cases h : i < j
  · fin_cases i <;> fin_cases j <;> first | contradiction | simp [decoded,pattern,Nat.testBit_bit_succ]
  · simp [decoded,h,tri _ _ (le_of_not_gt h)]

private theorem tabulated : ∀ z : Fin 1024, lookup z.val = fiveWeight (decoded z.val) := by
  decide +kernel

theorem lookup_eq (q : Fin 5 → Fin 5 → Bool) (tri : ∀ i j, j ≤ i → q i j = false) :
    lookup (pattern q) = fiveWeight q := by
  have h := tabulated ⟨pattern q,pattern_lt q⟩
  simpa only [read_pattern q tri] using h

def edge (m a i j : ℕ) : Bool :=
  decide (i < j) && ((i == 0) || (j == m+1) || (FiveCover.row a (j-1)).testBit (i-1))

private theorem row_ordered {a i j : ℕ} (h : (FiveCover.row a j).testBit i = true) : i < j := by
  by_contra! bad
  have hrow : FiveCover.row a j < 2^j := Nat.mod_lt _ (by positivity)
  have hpow : 2^j ≤ 2^i := Nat.pow_le_pow_right (by decide) bad
  rw [Nat.testBit_eq_false_of_lt (hrow.trans_le hpow)] at h
  contradiction

theorem edge_eq (m a : ℕ) (i j : Fin (m+2)) :
    edge m a i.val j.val = decide (addBoundsRel (FiveCover.triRel m a) i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,addBoundsRel]
  constructor
  · rintro ⟨hh,(h | h) | h⟩
    · exact Or.inl ⟨h,by omega⟩
    · exact Or.inr (Or.inl ⟨by omega,h⟩)
    · by_cases h0 : i.val = 0
      · exact Or.inl ⟨h0,by omega⟩
      by_cases ht : j.val = m+1
      · exact Or.inr (Or.inl ⟨by omega,ht⟩)
      exact Or.inr (Or.inr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,h⟩)
  · rintro (⟨h,h'⟩ | ⟨h,h'⟩ | ⟨hi,hj,h⟩)
    · exact ⟨by omega,Or.inl (Or.inl h)⟩
    · exact ⟨by omega,Or.inl (Or.inr h')⟩
    · have ord := row_ordered (show (FiveCover.row a (j.val-1)).testBit (i.val-1) = true from h)
      exact ⟨by omega,Or.inr h⟩

def fastW (m a : ℕ) : ℕ := allFive (m+2) fun v =>
  lookup (pattern (fun i j => edge m a (v i).val (v j).val))

theorem fastW_eq (m a : ℕ) :
    fastW m a = fiveScore (addBoundsRel (FiveCover.triRel m a)) := by
  symm
  apply fiveScore_eq_callback
  intro v hv
  simp only [← edge_eq]
  symm
  apply lookup_eq
  intro i j h
  simp [edge, show ¬ (v i).val < (v j).val from not_lt.mpr (hv.monotone h)]

#print axioms fastW_eq

end ThreeProblems.FiveLookup
