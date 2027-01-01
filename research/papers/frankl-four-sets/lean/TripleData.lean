import PaperConditions
namespace PaperSeven
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def D2_1 : Table := ⟨4, 1, 6, [0, 20, 16, 12, 12],
  [⟨1, 2, 3, 7, 8, 12⟩, ⟨1, 2, 4, 7, 8, 12⟩]⟩
theorem D2_1_valid : D2_1.valid := Table.sound D2_1 (by decide +kernel)
theorem D2_1_full : D2_1.certified 12 20 21 :=
  Table.audit_sound D2_1_valid (by decide +kernel)

def D2_2 : Table := ⟨4, 2, 6, [0, 16, 20, 12, 12],
  [⟨1, 2, 3, 8, 7, 12⟩, ⟨1, 2, 4, 8, 7, 12⟩]⟩
theorem D2_2_valid : D2_2.valid := Table.sound D2_2 (by decide +kernel)
theorem D2_2_full : D2_2.certified 12 20 21 :=
  Table.audit_sound D2_2_valid (by decide +kernel)

def D2_3 : Table := ⟨4, 3, 2, [0, 3, 3, 4, 2],
  [⟨1, 2, 3, 2, 2, 2⟩, ⟨1, 2, 4, 1, 1, 2⟩]⟩
theorem D2_3_valid : D2_3.valid := Table.sound D2_3 (by decide +kernel)
theorem D2_3_full : D2_3.certified 2 4 13 :=
  Table.audit_sound D2_3_valid (by decide +kernel)

def D2_4 : Table := ⟨4, 4, 2, [0, 3, 3, 2, 4],
  [⟨1, 2, 3, 1, 1, 2⟩, ⟨1, 2, 4, 2, 2, 2⟩]⟩
theorem D2_4_valid : D2_4.valid := Table.sound D2_4 (by decide +kernel)
theorem D2_4_full : D2_4.certified 2 4 13 :=
  Table.audit_sound D2_4_valid (by decide +kernel)

def D3_1 : Table := ⟨6, 1, 6, [0, 26, 22, 24, 12, 12, 12],
  [⟨1, 2, 3, 13, 14, 16⟩, ⟨1, 2, 4, 7, 8, 12⟩, ⟨3, 5, 6, 8, 12, 12⟩]⟩
theorem D3_1_valid : D3_1.valid := Table.sound D3_1 (by decide +kernel)
theorem D3_1_full : D3_1.certified 12 26 34 :=
  Table.audit_sound D3_1_valid (by decide +kernel)

def D3_2 : Table := ⟨6, 2, 6, [0, 22, 26, 24, 12, 12, 12],
  [⟨1, 2, 3, 14, 13, 16⟩, ⟨1, 2, 4, 8, 7, 12⟩, ⟨3, 5, 6, 8, 12, 12⟩]⟩
theorem D3_2_valid : D3_2.valid := Table.sound D3_2 (by decide +kernel)
theorem D3_2_full : D3_2.certified 12 26 34 :=
  Table.audit_sound D3_2_valid (by decide +kernel)

def D3_3 : Table := ⟨6, 3, 6, [0, 9, 9, 12, 6, 6, 6],
  [⟨1, 2, 3, 6, 6, 2⟩, ⟨1, 2, 4, 3, 3, 6⟩, ⟨3, 5, 6, 4, 6, 6⟩]⟩
theorem D3_3_valid : D3_3.valid := Table.sound D3_3 (by decide +kernel)
theorem D3_3_full : D3_3.certified 6 12 17 :=
  Table.audit_sound D3_3_valid (by decide +kernel)

def D3_4 : Table := ⟨6, 4, 3, [0, 6, 6, 6, 6, 3, 3],
  [⟨1, 2, 3, 3, 3, 4⟩, ⟨1, 2, 4, 3, 3, 3⟩, ⟨3, 5, 6, 2, 3, 3⟩]⟩
theorem D3_4_valid : D3_4.valid := Table.sound D3_4 (by decide +kernel)
theorem D3_4_full : D3_4.certified 3 6 17 :=
  Table.audit_sound D3_4_valid (by decide +kernel)

def D3_5 : Table := ⟨6, 5, 2, [0, 3, 3, 4, 2, 4, 2],
  [⟨1, 2, 3, 2, 2, 2⟩, ⟨1, 2, 4, 1, 1, 2⟩, ⟨3, 5, 6, 2, 2, 2⟩]⟩
theorem D3_5_valid : D3_5.valid := Table.sound D3_5 (by decide +kernel)
theorem D3_5_full : D3_5.certified 2 4 17 :=
  Table.audit_sound D3_5_valid (by decide +kernel)

def D3_6 : Table := ⟨6, 6, 4, [0, 6, 6, 8, 4, 5, 7],
  [⟨1, 2, 3, 4, 4, 4⟩, ⟨1, 2, 4, 2, 2, 4⟩, ⟨3, 5, 6, 4, 5, 3⟩]⟩
theorem D3_6_valid : D3_6.valid := Table.sound D3_6 (by decide +kernel)
theorem D3_6_full : D3_6.certified 4 8 17 :=
  Table.audit_sound D3_6_valid (by decide +kernel)

def D4_1 : Table := ⟨8, 1, 42, [0, 183, 153, 210, 48, 126, 168, 84, 84],
  [⟨1, 2, 3, 111, 120, 112⟩, ⟨1, 2, 4, 30, 33, 48⟩, ⟨3, 5, 6, 98, 126, 112⟩, ⟨6, 7, 8, 56, 84, 84⟩]⟩
theorem D4_1_valid : D4_1.valid := Table.sound D4_1 (by decide +kernel)
theorem D4_1_full : D4_1.certified 48 210 40 :=
  Table.audit_sound D4_1_valid (by decide +kernel)

def D4_2 : Table := ⟨8, 2, 42, [0, 155, 181, 210, 48, 126, 168, 84, 84],
  [⟨1, 2, 3, 118, 113, 112⟩, ⟨1, 2, 4, 37, 26, 48⟩, ⟨3, 5, 6, 98, 126, 112⟩, ⟨6, 7, 8, 56, 84, 84⟩]⟩
theorem D4_2_valid : D4_2.valid := Table.sound D4_2 (by decide +kernel)
theorem D4_2_full : D4_2.certified 48 210 40 :=
  Table.audit_sound D4_2_valid (by decide +kernel)

def D4_3 : Table := ⟨8, 3, 9, [0, 15, 15, 24, 6, 12, 18, 9, 9],
  [⟨1, 2, 3, 12, 12, 5⟩, ⟨1, 2, 4, 3, 3, 6⟩, ⟨3, 5, 6, 10, 12, 12⟩, ⟨6, 7, 8, 6, 9, 9⟩]⟩
theorem D4_3_valid : D4_3.valid := Table.sound D4_3 (by decide +kernel)
theorem D4_3_full : D4_3.certified 6 24 24 :=
  Table.audit_sound D4_3_valid (by decide +kernel)

def D4_4 : Table := ⟨8, 4, 12, [0, 24, 24, 30, 18, 18, 24, 12, 12],
  [⟨1, 2, 3, 15, 15, 16⟩, ⟨1, 2, 4, 9, 9, 6⟩, ⟨3, 5, 6, 14, 18, 16⟩, ⟨6, 7, 8, 8, 12, 12⟩]⟩
theorem D4_4_valid : D4_4.valid := Table.sound D4_4 (by decide +kernel)
theorem D4_4_full : D4_4.certified 12 30 23 :=
  Table.audit_sound D4_4_valid (by decide +kernel)

def D4_5 : Table := ⟨8, 5, 24, [0, 36, 36, 54, 24, 42, 48, 24, 24],
  [⟨1, 2, 3, 24, 27, 24⟩, ⟨1, 2, 4, 12, 9, 24⟩, ⟨3, 5, 6, 30, 18, 32⟩, ⟨6, 7, 8, 16, 24, 24⟩]⟩
theorem D4_5_valid : D4_5.valid := Table.sound D4_5 (by decide +kernel)
theorem D4_5_full : D4_5.certified 24 54 21 :=
  Table.audit_sound D4_5_valid (by decide +kernel)

def D4_6 : Table := ⟨8, 6, 6, [0, 9, 9, 12, 6, 6, 12, 6, 6],
  [⟨1, 2, 3, 6, 6, 6⟩, ⟨1, 2, 4, 3, 3, 6⟩, ⟨3, 5, 6, 6, 6, 2⟩, ⟨6, 7, 8, 4, 6, 6⟩]⟩
theorem D4_6_valid : D4_6.valid := Table.sound D4_6 (by decide +kernel)
theorem D4_6_full : D4_6.certified 6 12 19 :=
  Table.audit_sound D4_6_valid (by decide +kernel)

def D4_7 : Table := ⟨8, 7, 30, [0, 45, 45, 60, 30, 36, 54, 36, 30],
  [⟨1, 2, 3, 30, 30, 30⟩, ⟨1, 2, 4, 15, 15, 30⟩, ⟨3, 5, 6, 30, 36, 32⟩, ⟨6, 7, 8, 22, 6, 30⟩]⟩
theorem D4_7_valid : D4_7.valid := Table.sound D4_7 (by decide +kernel)
theorem D4_7_full : D4_7.certified 30 60 19 :=
  Table.audit_sound D4_7_valid (by decide +kernel)

def D4_8 : Table := ⟨8, 8, 30, [0, 45, 45, 60, 30, 36, 54, 22, 44],
  [⟨1, 2, 3, 30, 30, 30⟩, ⟨1, 2, 4, 15, 15, 30⟩, ⟨3, 5, 6, 30, 36, 32⟩, ⟨6, 7, 8, 22, 22, 14⟩]⟩
theorem D4_8_valid : D4_8.valid := Table.sound D4_8 (by decide +kernel)
theorem D4_8_full : D4_8.certified 22 60 19 :=
  Table.audit_sound D4_8_valid (by decide +kernel)

def FM1 : Table := ⟨4, 0, 6, [0, 14, 14, 14, 14],
  [⟨1, 2, 3, 0, 7, 7⟩, ⟨1, 2, 4, 7, 7, 7⟩, ⟨1, 3, 4, 7, 7, 7⟩]⟩
theorem FM1_valid : FM1.valid := Table.sound FM1 (by decide +kernel)
theorem FM1_full : FM1.certified 14 14 18 :=
  Table.audit_sound FM1_valid (by decide +kernel)

def FM2 : Table := ⟨5, 0, 8, [0, 21, 21, 14, 14, 14],
  [⟨1, 2, 3, 7, 7, 14⟩, ⟨1, 2, 4, 7, 7, 14⟩, ⟨1, 2, 5, 7, 7, 14⟩]⟩
theorem FM2_valid : FM2.valid := Table.sound FM2 (by decide +kernel)
theorem FM2_full : FM2.certified 14 21 23 :=
  Table.audit_sound FM2_valid (by decide +kernel)

def FM3 : Table := ⟨5, 0, 20, [0, 56, 35, 49, 49, 35],
  [⟨1, 2, 3, 21, 35, 21⟩, ⟨1, 3, 4, 21, 28, 28⟩, ⟨1, 4, 5, 14, 21, 35⟩]⟩
theorem FM3_valid : FM3.valid := Table.sound FM3 (by decide +kernel)
theorem FM3_full : FM3.certified 35 56 25 :=
  Table.audit_sound FM3_valid (by decide +kernel)

def FM4 : Table := ⟨6, 0, 108, [0, 378, 224, 294, 196, 189, 189],
  [⟨1, 2, 3, 133, 224, 154⟩, ⟨1, 3, 4, 119, 140, 196⟩, ⟨1, 5, 6, 126, 189, 189⟩]⟩
theorem FM4_valid : FM4.valid := Table.sound FM4 (by decide +kernel)
theorem FM4_full : FM4.certified 189 378 35 :=
  Table.audit_sound FM4_valid (by decide +kernel)

def FM5 : Table := ⟨7, 0, 12, [0, 42, 21, 21, 21, 21, 21, 21],
  [⟨1, 2, 3, 14, 21, 21⟩, ⟨1, 4, 5, 14, 21, 21⟩, ⟨1, 6, 7, 14, 21, 21⟩]⟩
theorem FM5_valid : FM5.valid := Table.sound FM5 (by decide +kernel)
theorem FM5_full : FM5.certified 21 42 39 :=
  Table.audit_sound FM5_valid (by decide +kernel)

def FT1 : Table := ⟨5, 0, 48, [0, 105, 105, 126, 126, 84],
  [⟨1, 2, 3, 42, 63, 70⟩, ⟨1, 2, 4, 63, 42, 56⟩, ⟨3, 4, 5, 56, 70, 84⟩]⟩
theorem FT1_valid : FT1.valid := Table.sound FT1 (by decide +kernel)
theorem FT1_full : FT1.certified 84 126 21 :=
  Table.audit_sound FT1_valid (by decide +kernel)

def FT2 : Table := ⟨6, 0, 24, [0, 63, 42, 63, 42, 63, 42],
  [⟨1, 2, 3, 28, 42, 35⟩, ⟨3, 4, 5, 28, 42, 28⟩, ⟨1, 5, 6, 35, 35, 42⟩]⟩
theorem FT2_valid : FT2.valid := Table.sound FT2 (by decide +kernel)
theorem FT2_full : FT2.certified 42 63 22 :=
  Table.audit_sound FT2_valid (by decide +kernel)

def FX : Table := ⟨9, 0, 12, [0, 21, 21, 21, 21, 21, 21, 42, 42, 42],
  [⟨1, 2, 7, 21, 21, 14⟩, ⟨3, 4, 8, 21, 21, 14⟩, ⟨5, 6, 9, 21, 21, 14⟩, ⟨7, 8, 9, 28, 28, 28⟩]⟩
theorem FX_valid : FX.valid := Table.sound FX (by decide +kernel)
theorem FX_full : FX.certified 21 42 31 :=
  Table.audit_sound FX_valid (by decide +kernel)

def FD : Table := ⟨8, 0, 12, [0, 21, 21, 21, 21, 42, 42, 42, 42],
  [⟨1, 2, 5, 21, 21, 14⟩, ⟨3, 4, 6, 21, 21, 14⟩, ⟨5, 7, 8, 28, 21, 21⟩, ⟨6, 7, 8, 28, 21, 21⟩]⟩
theorem FD_valid : FD.valid := Table.sound FD (by decide +kernel)
theorem FD_full : FD.certified 21 42 30 :=
  Table.audit_sound FD_valid (by decide +kernel)

def FE : Table := ⟨7, 0, 8, [0, 21, 21, 28, 14, 21, 21, 14],
  [⟨1, 2, 3, 14, 14, 14⟩, ⟨1, 2, 4, 7, 7, 14⟩, ⟨3, 5, 6, 14, 14, 14⟩, ⟨5, 6, 7, 7, 7, 14⟩]⟩
theorem FE_valid : FE.valid := Table.sound FE (by decide +kernel)
theorem FE_full : FE.certified 14 28 29 :=
  Table.audit_sound FE_valid (by decide +kernel)

def F4 : Table := ⟨8, 0, 24, [0, 42, 42, 63, 42, 63, 42, 63, 63],
  [⟨1, 3, 5, 42, 35, 35⟩, ⟨2, 3, 7, 42, 28, 28⟩, ⟨4, 5, 8, 42, 28, 28⟩, ⟨6, 7, 8, 42, 35, 35⟩]⟩
theorem F4_valid : F4.valid := Table.sound F4 (by decide +kernel)
theorem F4_full : F4.certified 42 63 24 :=
  Table.audit_sound F4_valid (by decide +kernel)

def FE1 : Table := ⟨7, 0, 48, [0, 105, 105, 126, 126, 84, 126, 84],
  [⟨1, 2, 3, 63, 63, 70⟩, ⟨1, 2, 4, 42, 42, 56⟩, ⟨3, 5, 6, 56, 84, 70⟩, ⟨4, 6, 7, 70, 56, 84⟩]⟩
theorem FE1_valid : FE1.valid := Table.sound FE1 (by decide +kernel)
theorem FE1_full : FE1.certified 84 126 23 :=
  Table.audit_sound FE1_valid (by decide +kernel)

def FE2 : Table := ⟨6, 0, 18, [0, 42, 42, 42, 42, 42, 42],
  [⟨1, 2, 3, 21, 21, 28⟩, ⟨1, 2, 4, 21, 21, 14⟩, ⟨3, 5, 6, 14, 21, 21⟩, ⟨4, 5, 6, 28, 21, 21⟩]⟩
theorem FE2_valid : FE2.valid := Table.sound FE2 (by decide +kernel)
theorem FE2_full : FE2.certified 42 42 20 :=
  Table.audit_sound FE2_valid (by decide +kernel)

def FP : Table := ⟨11, 0, 24, [0, 42, 42, 84, 63, 105, 63, 105, 63, 84, 42, 42],
  [⟨1, 2, 3, 42, 42, 28⟩, ⟨3, 4, 5, 56, 63, 49⟩, ⟨5, 6, 7, 56, 63, 56⟩, ⟨7, 8, 9, 49, 63, 56⟩, ⟨9, 10, 11, 28, 42, 42⟩]⟩
theorem FP_valid : FP.valid := Table.sound FP (by decide +kernel)
theorem FP_full : FP.certified 42 105 39 :=
  Table.audit_sound FP_valid (by decide +kernel)

def FZ : Table := ⟨10, 0, 96, [0, 252, 252, 399, 168, 273, 420, 336, 252, 168, 168],
  [⟨1, 2, 3, 168, 168, 168⟩, ⟨1, 2, 4, 84, 84, 168⟩, ⟨3, 5, 6, 231, 273, 224⟩, ⟨6, 7, 8, 196, 224, 252⟩, ⟨7, 9, 10, 112, 168, 168⟩]⟩
theorem FZ_valid : FZ.valid := Table.sound FZ (by decide +kernel)
theorem FZ_full : FZ.certified 168 420 38 :=
  Table.audit_sound FZ_valid (by decide +kernel)

def FY : Table := ⟨9, 0, 8, [0, 21, 21, 14, 28, 14, 28, 21, 21, 14],
  [⟨1, 2, 4, 14, 14, 14⟩, ⟨3, 4, 6, 14, 14, 14⟩, ⟨5, 7, 8, 14, 7, 7⟩, ⟨6, 7, 8, 14, 14, 14⟩, ⟨1, 2, 9, 7, 7, 14⟩]⟩
theorem FY_valid : FY.valid := Table.sound FY (by decide +kernel)
theorem FY_full : FY.certified 14 28 31 :=
  Table.audit_sound FY_valid (by decide +kernel)

def FC : Table := ⟨10, 0, 24, [0, 63, 42, 63, 42, 63, 42, 63, 42, 63, 42],
  [⟨1, 2, 3, 28, 42, 35⟩, ⟨3, 4, 5, 28, 42, 28⟩, ⟨5, 6, 7, 35, 42, 28⟩, ⟨7, 8, 9, 35, 42, 28⟩, ⟨1, 9, 10, 35, 35, 42⟩]⟩
theorem FC_valid : FC.valid := Table.sound FC (by decide +kernel)
theorem FC_full : FC.certified 42 63 26 :=
  Table.audit_sound FC_valid (by decide +kernel)

def tables : List Table := [D2_1, D2_2, D2_3, D2_4, D3_1, D3_2, D3_3, D3_4, D3_5, D3_6, D4_1, D4_2, D4_3, D4_4, D4_5, D4_6, D4_7, D4_8, FM1, FM2, FM3, FM4, FM5, FT1, FT2, FX, FD, FE, F4, FE1, FE2, FP, FZ, FY, FC]
theorem allValid : ∀ d ∈ tables, d.valid := by
  intro d hd
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact D2_1_valid
  · exact D2_2_valid
  · exact D2_3_valid
  · exact D2_4_valid
  · exact D3_1_valid
  · exact D3_2_valid
  · exact D3_3_valid
  · exact D3_4_valid
  · exact D3_5_valid
  · exact D3_6_valid
  · exact D4_1_valid
  · exact D4_2_valid
  · exact D4_3_valid
  · exact D4_4_valid
  · exact D4_5_valid
  · exact D4_6_valid
  · exact D4_7_valid
  · exact D4_8_valid
  · exact FM1_valid
  · exact FM2_valid
  · exact FM3_valid
  · exact FM4_valid
  · exact FM5_valid
  · exact FT1_valid
  · exact FT2_valid
  · exact FX_valid
  · exact FD_valid
  · exact FE_valid
  · exact F4_valid
  · exact FE1_valid
  · exact FE2_valid
  · exact FP_valid
  · exact FZ_valid
  · exact FY_valid
  · exact FC_valid

theorem allCertified : ∀ d ∈ tables, ∃ lo hi cap, d.certified lo hi cap := by
  intro d hd
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,D2_1_full⟩
  · exact ⟨_,_,_,D2_2_full⟩
  · exact ⟨_,_,_,D2_3_full⟩
  · exact ⟨_,_,_,D2_4_full⟩
  · exact ⟨_,_,_,D3_1_full⟩
  · exact ⟨_,_,_,D3_2_full⟩
  · exact ⟨_,_,_,D3_3_full⟩
  · exact ⟨_,_,_,D3_4_full⟩
  · exact ⟨_,_,_,D3_5_full⟩
  · exact ⟨_,_,_,D3_6_full⟩
  · exact ⟨_,_,_,D4_1_full⟩
  · exact ⟨_,_,_,D4_2_full⟩
  · exact ⟨_,_,_,D4_3_full⟩
  · exact ⟨_,_,_,D4_4_full⟩
  · exact ⟨_,_,_,D4_5_full⟩
  · exact ⟨_,_,_,D4_6_full⟩
  · exact ⟨_,_,_,D4_7_full⟩
  · exact ⟨_,_,_,D4_8_full⟩
  · exact ⟨_,_,_,FM1_full⟩
  · exact ⟨_,_,_,FM2_full⟩
  · exact ⟨_,_,_,FM3_full⟩
  · exact ⟨_,_,_,FM4_full⟩
  · exact ⟨_,_,_,FM5_full⟩
  · exact ⟨_,_,_,FT1_full⟩
  · exact ⟨_,_,_,FT2_full⟩
  · exact ⟨_,_,_,FX_full⟩
  · exact ⟨_,_,_,FD_full⟩
  · exact ⟨_,_,_,FE_full⟩
  · exact ⟨_,_,_,F4_full⟩
  · exact ⟨_,_,_,FE1_full⟩
  · exact ⟨_,_,_,FE2_full⟩
  · exact ⟨_,_,_,FP_full⟩
  · exact ⟨_,_,_,FZ_full⟩
  · exact ⟨_,_,_,FY_full⟩
  · exact ⟨_,_,_,FC_full⟩

#print axioms hit_finset
#print axioms allValid
#print axioms deletion_bound
#print axioms allCertified
#print axioms FM2_full
#print axioms FM5_full
end PaperSeven
