import TextLogic.Overlay.Portable
import DDF.Kernel.TextLogic.Profiles
import DDF.Kernel.TextLogic.Passages
import DDF.Kernel.TextLogic.Speech

namespace DDF.Kernel.TextLogicBridge
open TextLogic.Overlay
open TextLogic.OverlayCertificates.C0ecc31e0c502d416e338f67d2647dcc510b60fdcddcdf7c6344168a22d921cd1
def studyText := include_str "study.json"
def catalogText := include_str "../../../../../docs/research/text-to-logic/overlays/chapter4_eden_to_emmaus.json"
def studyHash := "8b6af1916e083c97d50753c079dfaacd01a4de2030edc28c426c95da7f277c1d"
def runHash := "0ecc31e0c502d416e338f67d2647dcc510b60fdcddcdf7c6344168a22d921cd1"
def rulesHash := "def7e881fffa97cdfa6c839d430c62e3616c0171d1da6098559d7557c055b8dc"
structure Certified where
  id : String
  tags : List String
  p : Problem
  gs : List Bits
  answer : Option Results
  invariant : Bool
  checked : solve p gs = answer
  stable : profileInvariant p gs = invariant

structure Grounded where
  forms : List (TextLogic.PForm Nat)
  name : Lean.Name
  witness : ∃ v : Nat → Bool, ∀ f ∈ forms, TextLogic.PForm.eval v f = true

def groundings : List Grounded := [
  ⟨TextLogic.DDFCertificates.P01.grounding, ``TextLogic.DDFCertificates.P01.has_model, TextLogic.DDFCertificates.P01.has_model⟩,
  ⟨TextLogic.DDFCertificates.P02.grounding, ``TextLogic.DDFCertificates.P02.has_model, TextLogic.DDFCertificates.P02.has_model⟩,
  ⟨TextLogic.DDFCertificates.P03.grounding, ``TextLogic.DDFCertificates.P03.has_model, TextLogic.DDFCertificates.P03.has_model⟩,
  ⟨TextLogic.DDFCertificates.P04.grounding, ``TextLogic.DDFCertificates.P04.has_model, TextLogic.DDFCertificates.P04.has_model⟩,
  ⟨TextLogic.DDFCertificates.P05.grounding, ``TextLogic.DDFCertificates.P05.has_model, TextLogic.DDFCertificates.P05.has_model⟩,
  ⟨TextLogic.DDFCertificates.P06.grounding, ``TextLogic.DDFCertificates.P06.has_model, TextLogic.DDFCertificates.P06.has_model⟩,
  ⟨TextLogic.DDFCertificates.P07.grounding, ``TextLogic.DDFCertificates.P07.has_model, TextLogic.DDFCertificates.P07.has_model⟩,
  ⟨TextLogic.DDFCertificates.P08.grounding, ``TextLogic.DDFCertificates.P08.has_model, TextLogic.DDFCertificates.P08.has_model⟩,
  ⟨TextLogic.DDFCertificates.P09.grounding, ``TextLogic.DDFCertificates.P09.has_model, TextLogic.DDFCertificates.P09.has_model⟩,
  ⟨TextLogic.DDFCertificates.P10.grounding, ``TextLogic.DDFCertificates.P10.has_model, TextLogic.DDFCertificates.P10.has_model⟩,
  ⟨TextLogic.DDFCertificates.P11.grounding, ``TextLogic.DDFCertificates.P11.has_model, TextLogic.DDFCertificates.P11.has_model⟩,
  ⟨TextLogic.DDFCertificates.P12.grounding, ``TextLogic.DDFCertificates.P12.has_model, TextLogic.DDFCertificates.P12.has_model⟩,
  ⟨TextLogic.DDFCertificates.P13.grounding, ``TextLogic.DDFCertificates.P13.has_model, TextLogic.DDFCertificates.P13.has_model⟩,
  ⟨TextLogic.DDFCertificates.P14.grounding, ``TextLogic.DDFCertificates.P14.has_model, TextLogic.DDFCertificates.P14.has_model⟩,
  ⟨TextLogic.DDFCertificates.P15.grounding, ``TextLogic.DDFCertificates.P15.has_model, TextLogic.DDFCertificates.P15.has_model⟩,
  ⟨TextLogic.DDFCertificates.P16.grounding, ``TextLogic.DDFCertificates.P16.has_model, TextLogic.DDFCertificates.P16.has_model⟩,
  ⟨TextLogic.DDFCertificates.P17.grounding, ``TextLogic.DDFCertificates.P17.has_model, TextLogic.DDFCertificates.P17.has_model⟩,
  ⟨TextLogic.DDFCertificates.P18.grounding, ``TextLogic.DDFCertificates.P18.has_model, TextLogic.DDFCertificates.P18.has_model⟩,
  ⟨TextLogic.DDFCertificates.P19.grounding, ``TextLogic.DDFCertificates.P19.has_model, TextLogic.DDFCertificates.P19.has_model⟩,
  ⟨TextLogic.DDFCertificates.P20.grounding, ``TextLogic.DDFCertificates.P20.has_model, TextLogic.DDFCertificates.P20.has_model⟩,
  ⟨TextLogic.DDFCertificates.P21.grounding, ``TextLogic.DDFCertificates.P21.has_model, TextLogic.DDFCertificates.P21.has_model⟩,
  ⟨TextLogic.DDFCertificates.P22.grounding, ``TextLogic.DDFCertificates.P22.has_model, TextLogic.DDFCertificates.P22.has_model⟩,
  ⟨TextLogic.DDFCertificates.P23.grounding, ``TextLogic.DDFCertificates.P23.has_model, TextLogic.DDFCertificates.P23.has_model⟩,
  ⟨TextLogic.DDFCertificates.P24.grounding, ``TextLogic.DDFCertificates.P24.has_model, TextLogic.DDFCertificates.P24.has_model⟩,
  ⟨TextLogic.DDFCertificates.P25.grounding, ``TextLogic.DDFCertificates.P25.has_model, TextLogic.DDFCertificates.P25.has_model⟩,
  ⟨TextLogic.DDFCertificates.P26.grounding, ``TextLogic.DDFCertificates.P26.has_model, TextLogic.DDFCertificates.P26.has_model⟩,
  ⟨TextLogic.DDFCertificates.P27.grounding, ``TextLogic.DDFCertificates.P27.has_model, TextLogic.DDFCertificates.P27.has_model⟩,
  ⟨TextLogic.DDFCertificates.P28.grounding, ``TextLogic.DDFCertificates.P28.has_model, TextLogic.DDFCertificates.P28.has_model⟩,
  ⟨TextLogic.DDFCertificates.P29.grounding, ``TextLogic.DDFCertificates.P29.has_model, TextLogic.DDFCertificates.P29.has_model⟩,
  ⟨TextLogic.DDFCertificates.P30.grounding, ``TextLogic.DDFCertificates.P30.has_model, TextLogic.DDFCertificates.P30.has_model⟩,
  ⟨TextLogic.DDFCertificates.P31.grounding, ``TextLogic.DDFCertificates.P31.has_model, TextLogic.DDFCertificates.P31.has_model⟩,
  ⟨TextLogic.DDFCertificates.P32.grounding, ``TextLogic.DDFCertificates.P32.has_model, TextLogic.DDFCertificates.P32.has_model⟩,
  ⟨TextLogic.DDFCertificates.P33.grounding, ``TextLogic.DDFCertificates.P33.has_model, TextLogic.DDFCertificates.P33.has_model⟩,
  ⟨TextLogic.DDFCertificates.P34.grounding, ``TextLogic.DDFCertificates.P34.has_model, TextLogic.DDFCertificates.P34.has_model⟩]

def garden_boundary : Certified := ⟨"garden_boundary",[],p0,profiles0,answer0,true,verified0,invariant0⟩
def garden_tasks : Certified := ⟨"garden_tasks",[],p1,profiles1,answer1,true,verified1,invariant1⟩
def divided_vocation : Certified := ⟨"divided_vocation",["V1", "V2"],p2,profiles2,answer2,false,verified2,invariant2⟩
def fragment_he : Certified := ⟨"fragment_he",[],p3,profiles3,answer3,true,verified3,invariant3⟩
def fragment_pe : Certified := ⟨"fragment_pe",["W1", "W2"],p4,profiles4,answer4,false,verified4,invariant4⟩
def fragment_supply : Certified := ⟨"fragment_supply",["W1", "W2", "W3"],p5,profiles5,answer5,false,verified5,invariant5⟩
def serpent_question : Certified := ⟨"serpent_question",["W1", "W2", "S1", "S2", "S0"],p6,profiles6,answer6,false,verified6,invariant6⟩
def universal_negation : Certified := ⟨"universal_negation",["N1", "N2"],p7,profiles7,answer7,false,verified7,invariant7⟩
def negated_universal : Certified := ⟨"negated_universal",["N1", "N2"],p8,profiles8,answer8,false,verified8,invariant8⟩
def recognition : Certified := ⟨"recognition",[],p9,profiles9,answer9,true,verified9,invariant9⟩
def eyes_concrete : Certified := ⟨"eyes_concrete",["F1", "F2"],p10,profiles10,answer10,false,verified10,invariant10⟩
def eyes_opened : Certified := ⟨"eyes_opened",["F1", "F2"],p11,profiles11,answer11,false,verified11,invariant11⟩
def papyrus_limit : Certified := ⟨"papyrus_limit",[],p12,profiles12,answer12,true,verified12,invariant12⟩
def short_answer : Certified := ⟨"short_answer",["L4"],p13,profiles13,answer13,false,verified13,invariant13⟩
def citation_D8 : Certified := ⟨"citation_D8",["D8"],p14,profiles14,answer14,false,verified14,invariant14⟩
def citation_D13 : Certified := ⟨"citation_D13",["D13"],p15,profiles15,answer15,false,verified15,invariant15⟩
def citation_D16 : Certified := ⟨"citation_D16",["D16"],p16,profiles16,answer16,false,verified16,invariant16⟩
def citation_P11 : Certified := ⟨"citation_P11",["P11"],p17,profiles17,answer17,false,verified17,invariant17⟩
def citation_P12 : Certified := ⟨"citation_P12",["P12"],p18,profiles18,answer18,false,verified18,invariant18⟩
def wilderness_typology : Certified := ⟨"wilderness_typology",["T"],p19,profiles19,answer19,false,verified19,invariant19⟩
def hagar_control : Certified := ⟨"hagar_control",[],p20,profiles20,answer20,true,verified20,invariant20⟩
def elisha_control : Certified := ⟨"elisha_control",[],p21,profiles21,answer21,true,verified21,invariant21⟩
def two_openings : Certified := ⟨"two_openings",[],p22,profiles22,answer22,true,verified22,invariant22⟩
def shared_phrase : Certified := ⟨"shared_phrase",[],p23,profiles23,answer23,true,verified23,invariant23⟩
def lexical_link : Certified := ⟨"lexical_link",["E"],p24,profiles24,answer24,false,verified24,invariant24⟩
def emmaus_echo : Certified := ⟨"emmaus_echo",["E", "A"],p25,profiles25,answer25,false,verified25,invariant25⟩
def restoration : Certified := ⟨"restoration",["E", "A", "B"],p26,profiles26,answer26,false,verified26,invariant26⟩
def eph_causal : Certified := ⟨"eph_causal",["RC", "RK", "RR"],p27,profiles27,answer27,false,verified27,invariant27⟩
def eph_consecutive : Certified := ⟨"eph_consecutive",["RC", "RK", "RR"],p28,profiles28,answer28,false,verified28,invariant28⟩
def eph_relative : Certified := ⟨"eph_relative",["RC", "RK", "RR"],p29,profiles29,answer29,false,verified29,invariant29⟩
def adam_christ : Certified := ⟨"adam_christ",[],p30,profiles30,answer30,true,verified30,invariant30⟩
def pauline_extent : Certified := ⟨"pauline_extent",[],p31,profiles31,answer31,true,verified31,invariant31⟩
def sinaiticus_correction : Certified := ⟨"sinaiticus_correction",[],p32,profiles32,answer32,true,verified32,invariant32⟩
def first_hand : Certified := ⟨"first_hand",["C18"],p33,profiles33,answer33,false,verified33,invariant33⟩

def certified : List Certified := [garden_boundary, garden_tasks, divided_vocation, fragment_he, fragment_pe, fragment_supply, serpent_question, universal_negation, negated_universal, recognition, eyes_concrete, eyes_opened, papyrus_limit, short_answer, citation_D8, citation_D13, citation_D16, citation_P11, citation_P12, wilderness_typology, hagar_control, elisha_control, two_openings, shared_phrase, lexical_link, emmaus_echo, restoration, eph_causal, eph_consecutive, eph_relative, adam_christ, pauline_extent, sinaiticus_correction, first_hand]
end DDF.Kernel.TextLogicBridge
