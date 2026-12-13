import FCPositive.PairFacts00
import FCPositive.PairFacts01
import FCPositive.PairFacts02
import FCPositive.PairFacts03
import FCPositive.PairFacts04
import FCPositive.PairFacts05
import FCPositive.PairFacts06
import FCPositive.PairFacts07
import FCPositive.PairFacts08
import FCPositive.PairFacts09
import FCPositive.PairFacts10
import FCPositive.PairFacts11
import FCPositive.PairFacts12
import FCPositive.PairFacts13
import FCPositive.PairFacts14
import FCPositive.PairFacts15
import FCPositive.PairFacts16
import FCPositive.PairSound

namespace FCPositive

open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open Paired

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem good (i : Fin 198) : Genuine (root i) := by
  fin_cases i
  · exact genuine000
  · exact genuine001
  · exact genuine002
  · exact genuine003
  · exact genuine004
  · exact genuine005
  · exact genuine006
  · exact genuine007
  · exact genuine008
  · exact genuine009
  · exact genuine010
  · exact genuine011
  · exact genuine012
  · exact genuine013
  · exact genuine014
  · exact genuine015
  · exact genuine016
  · exact genuine017
  · exact genuine018
  · exact genuine019
  · exact genuine020
  · exact genuine021
  · exact genuine022
  · exact genuine023
  · exact genuine024
  · exact genuine025
  · exact genuine026
  · exact genuine027
  · exact genuine028
  · exact genuine029
  · exact genuine030
  · exact genuine031
  · exact genuine032
  · exact genuine033
  · exact genuine034
  · exact genuine035
  · exact genuine036
  · exact genuine037
  · exact genuine038
  · exact genuine039
  · exact genuine040
  · exact genuine041
  · exact genuine042
  · exact genuine043
  · exact genuine044
  · exact genuine045
  · exact genuine046
  · exact genuine047
  · exact genuine048
  · exact genuine049
  · exact genuine050
  · exact genuine051
  · exact genuine052
  · exact genuine053
  · exact genuine054
  · exact genuine055
  · exact genuine056
  · exact genuine057
  · exact genuine058
  · exact genuine059
  · exact genuine060
  · exact genuine061
  · exact genuine062
  · exact genuine063
  · exact genuine064
  · exact genuine065
  · exact genuine066
  · exact genuine067
  · exact genuine068
  · exact genuine069
  · exact genuine070
  · exact genuine071
  · exact genuine072
  · exact genuine073
  · exact genuine074
  · exact genuine075
  · exact genuine076
  · exact genuine077
  · exact genuine078
  · exact genuine079
  · exact genuine080
  · exact genuine081
  · exact genuine082
  · exact genuine083
  · exact genuine084
  · exact genuine085
  · exact genuine086
  · exact genuine087
  · exact genuine088
  · exact genuine089
  · exact genuine090
  · exact genuine091
  · exact genuine092
  · exact genuine093
  · exact genuine094
  · exact genuine095
  · exact genuine096
  · exact genuine097
  · exact genuine098
  · exact genuine099
  · exact genuine100
  · exact genuine101
  · exact genuine102
  · exact genuine103
  · exact genuine104
  · exact genuine105
  · exact genuine106
  · exact genuine107
  · exact genuine108
  · exact genuine109
  · exact genuine110
  · exact genuine111
  · exact genuine112
  · exact genuine113
  · exact genuine114
  · exact genuine115
  · exact genuine116
  · exact genuine117
  · exact genuine118
  · exact genuine119
  · exact genuine120
  · exact genuine121
  · exact genuine122
  · exact genuine123
  · exact genuine124
  · exact genuine125
  · exact genuine126
  · exact genuine127
  · exact genuine128
  · exact genuine129
  · exact genuine130
  · exact genuine131
  · exact genuine132
  · exact genuine133
  · exact genuine134
  · exact genuine135
  · exact genuine136
  · exact genuine137
  · exact genuine138
  · exact genuine139
  · exact genuine140
  · exact genuine141
  · exact genuine142
  · exact genuine143
  · exact genuine144
  · exact genuine145
  · exact genuine146
  · exact genuine147
  · exact genuine148
  · exact genuine149
  · exact genuine150
  · exact genuine151
  · exact genuine152
  · exact genuine153
  · exact genuine154
  · exact genuine155
  · exact genuine156
  · exact genuine157
  · exact genuine158
  · exact genuine159
  · exact genuine160
  · exact genuine161
  · exact genuine162
  · exact genuine163
  · exact genuine164
  · exact genuine165
  · exact genuine166
  · exact genuine167
  · exact genuine168
  · exact genuine169
  · exact genuine170
  · exact genuine171
  · exact genuine172
  · exact genuine173
  · exact genuine174
  · exact genuine175
  · exact genuine176
  · exact genuine177
  · exact genuine178
  · exact genuine179
  · exact genuine180
  · exact genuine181
  · exact genuine182
  · exact genuine183
  · exact genuine184
  · exact genuine185
  · exact genuine186
  · exact genuine187
  · exact genuine188
  · exact genuine189
  · exact genuine190
  · exact genuine191
  · exact genuine192
  · exact genuine193
  · exact genuine194
  · exact genuine195
  · exact genuine196
  · exact genuine197

private theorem pairs (i j : Fin 198) : checkPair (root i) (root j) = true := by
  fin_cases i
  · exact pair000 j
  · exact pair001 j
  · exact pair002 j
  · exact pair003 j
  · exact pair004 j
  · exact pair005 j
  · exact pair006 j
  · exact pair007 j
  · exact pair008 j
  · exact pair009 j
  · exact pair010 j
  · exact pair011 j
  · exact pair012 j
  · exact pair013 j
  · exact pair014 j
  · exact pair015 j
  · exact pair016 j
  · exact pair017 j
  · exact pair018 j
  · exact pair019 j
  · exact pair020 j
  · exact pair021 j
  · exact pair022 j
  · exact pair023 j
  · exact pair024 j
  · exact pair025 j
  · exact pair026 j
  · exact pair027 j
  · exact pair028 j
  · exact pair029 j
  · exact pair030 j
  · exact pair031 j
  · exact pair032 j
  · exact pair033 j
  · exact pair034 j
  · exact pair035 j
  · exact pair036 j
  · exact pair037 j
  · exact pair038 j
  · exact pair039 j
  · exact pair040 j
  · exact pair041 j
  · exact pair042 j
  · exact pair043 j
  · exact pair044 j
  · exact pair045 j
  · exact pair046 j
  · exact pair047 j
  · exact pair048 j
  · exact pair049 j
  · exact pair050 j
  · exact pair051 j
  · exact pair052 j
  · exact pair053 j
  · exact pair054 j
  · exact pair055 j
  · exact pair056 j
  · exact pair057 j
  · exact pair058 j
  · exact pair059 j
  · exact pair060 j
  · exact pair061 j
  · exact pair062 j
  · exact pair063 j
  · exact pair064 j
  · exact pair065 j
  · exact pair066 j
  · exact pair067 j
  · exact pair068 j
  · exact pair069 j
  · exact pair070 j
  · exact pair071 j
  · exact pair072 j
  · exact pair073 j
  · exact pair074 j
  · exact pair075 j
  · exact pair076 j
  · exact pair077 j
  · exact pair078 j
  · exact pair079 j
  · exact pair080 j
  · exact pair081 j
  · exact pair082 j
  · exact pair083 j
  · exact pair084 j
  · exact pair085 j
  · exact pair086 j
  · exact pair087 j
  · exact pair088 j
  · exact pair089 j
  · exact pair090 j
  · exact pair091 j
  · exact pair092 j
  · exact pair093 j
  · exact pair094 j
  · exact pair095 j
  · exact pair096 j
  · exact pair097 j
  · exact pair098 j
  · exact pair099 j
  · exact pair100 j
  · exact pair101 j
  · exact pair102 j
  · exact pair103 j
  · exact pair104 j
  · exact pair105 j
  · exact pair106 j
  · exact pair107 j
  · exact pair108 j
  · exact pair109 j
  · exact pair110 j
  · exact pair111 j
  · exact pair112 j
  · exact pair113 j
  · exact pair114 j
  · exact pair115 j
  · exact pair116 j
  · exact pair117 j
  · exact pair118 j
  · exact pair119 j
  · exact pair120 j
  · exact pair121 j
  · exact pair122 j
  · exact pair123 j
  · exact pair124 j
  · exact pair125 j
  · exact pair126 j
  · exact pair127 j
  · exact pair128 j
  · exact pair129 j
  · exact pair130 j
  · exact pair131 j
  · exact pair132 j
  · exact pair133 j
  · exact pair134 j
  · exact pair135 j
  · exact pair136 j
  · exact pair137 j
  · exact pair138 j
  · exact pair139 j
  · exact pair140 j
  · exact pair141 j
  · exact pair142 j
  · exact pair143 j
  · exact pair144 j
  · exact pair145 j
  · exact pair146 j
  · exact pair147 j
  · exact pair148 j
  · exact pair149 j
  · exact pair150 j
  · exact pair151 j
  · exact pair152 j
  · exact pair153 j
  · exact pair154 j
  · exact pair155 j
  · exact pair156 j
  · exact pair157 j
  · exact pair158 j
  · exact pair159 j
  · exact pair160 j
  · exact pair161 j
  · exact pair162 j
  · exact pair163 j
  · exact pair164 j
  · exact pair165 j
  · exact pair166 j
  · exact pair167 j
  · exact pair168 j
  · exact pair169 j
  · exact pair170 j
  · exact pair171 j
  · exact pair172 j
  · exact pair173 j
  · exact pair174 j
  · exact pair175 j
  · exact pair176 j
  · exact pair177 j
  · exact pair178 j
  · exact pair179 j
  · exact pair180 j
  · exact pair181 j
  · exact pair182 j
  · exact pair183 j
  · exact pair184 j
  · exact pair185 j
  · exact pair186 j
  · exact pair187 j
  · exact pair188 j
  · exact pair189 j
  · exact pair190 j
  · exact pair191 j
  · exact pair192 j
  · exact pair193 j
  · exact pair194 j
  · exact pair195 j
  · exact pair196 j
  · exact pair197 j

theorem pairSides_cover (d dy : ℕ) (A B : List ℕ) (y b : Fin 9) (e : Equiv.Perm (Fin 8))
    (ha : (d=6 ∧ A ∈ Six.bases) ∨ (d=7 ∧ A ∈ Seven.bases))
    (hb : (dy=6 ∧ B ∈ Six.bases) ∨ (dy=7 ∧ B ∈ Seven.bases))
    (le : d ≤ dy) (sm : vertexDegree (maskFamily 9 A) y ≤ dy)
    (de : d + vertexDegree (maskFamily 9 A) y = dy + vertexDegree (maskFamily 9 B) b)
    (iso : rename e (deleteVertexFamily b (maskFamily 9 B)) = deleteVertexFamily y (maskFamily 9 A)) :
    ∃ p ∈ pairSides, p.base=A ∧ p.marker=y.val ∧ p.degree=dy ∧
      maskFamily 10 p.extra = ((incident b (maskFamily 9 B)).map e.finsetCongr.toEmbedding).image
        (fun t : Finset (Fin 8) => markedBlock (t.map y.succAboveEmb)) :=
  pairSides_from_checks good pairs d dy A B y b e ha hb le sm de iso

theorem pairSides_count : pairSides.length = 3337 := by decide +kernel

#print axioms pairSides_cover

end FCPositive
