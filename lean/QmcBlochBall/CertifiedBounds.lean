/-
  QmcBlochBall.CertifiedBounds
  Auto-generated from cert_final.json (0 Mathlib, 0 sorry, 0 native_decide).
  Kernel-verifies all 18 contiguous segments covering [-1, -1/3] via
  mobius_endpoint_lemma, plus [-1/3, 0] via middle_s_regime_exact
  and [0, 1/3) via positive_s_regime, for Pythagorean c = 999/1049:
    - d = 1     ([APS25]+[BBKL26], mu = 9/10)    : alpha >= 61480 / 100000 = 0.61480
    - d = 14/15 ([GSS25],          mu = 879/1000): alpha >= 61184 / 100000 = 0.61184
-/
import QmcBlochBall.MatchingReduction

namespace QmcBlochBall

def QScale   : Int := 1000000000000000
def MuD1     : Int :=  900000000000000
def MuD14    : Int :=  879000000000000
def C2C1Lo   : Int := 769837140512207

structure CertSeg where
  sa    : Int
  sb    : Int
  y_lo  : Int
  y_hi  : Int
  A0_1  : Int
  A1_1  : Int
  A0_14 : Int
  A1_14 : Int
  deriving Repr

def checkSegD1 (s : CertSeg) : Bool :=
  decide (2 * 61480 * QScale * (QScale + s.y_lo) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * s.y_lo)) &&
  decide (2 * 61480 * QScale * (QScale + s.y_hi) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * s.y_hi))

def checkSegD14 (s : CertSeg) : Bool :=
  decide (2 * 61184 * QScale * (QScale + s.y_lo) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * s.y_lo)) &&
  decide (2 * 61184 * QScale * (QScale + s.y_hi) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * s.y_hi))

def checkSegOrder (s : CertSeg) : Bool :=
  decide (s.sa < s.sb) && decide (0 ≤ s.y_lo) && decide (s.y_lo ≤ s.y_hi)

def checkChain (prevSb : Int) : List CertSeg → Bool
  | [] => decide (-QScale ≤ 3 * prevSb)
  | s :: rest => decide (s.sa = prevSb) && checkSegOrder s && checkSegD1 s && checkSegD14 s && checkChain s.sb rest

theorem checkChain_d1_sound (prevSb : Int) (segs : List CertSeg)
    (h : checkChain prevSb segs = true) (s : CertSeg) (hmem : s ∈ segs) (y : Int)
    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :
    2 * 61480 * QScale * (QScale + y) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * y) := by
  induction segs generalizing prevSb with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold checkChain at h
    simp only [Bool.and_eq_true] at h
    cases hmem with
    | head =>
      have hd1 : checkSegD1 s = true := h.1.1.2
      unfold checkSegD1 at hd1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd1
      exact mobius_endpoint_lemma s.A0_1 s.A1_1 QScale 61480 100000 s.y_lo s.y_hi y hlo hhi hd1.1 hd1.2
    | tail _ htl =>
      exact ih hd.sb h.2 htl

theorem checkChain_d14_sound (prevSb : Int) (segs : List CertSeg)
    (h : checkChain prevSb segs = true) (s : CertSeg) (hmem : s ∈ segs) (y : Int)
    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :
    2 * 61184 * QScale * (QScale + y) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * y) := by
  induction segs generalizing prevSb with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold checkChain at h
    simp only [Bool.and_eq_true] at h
    cases hmem with
    | head =>
      have hd14 : checkSegD14 s = true := h.1.2
      unfold checkSegD14 at hd14
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd14
      exact mobius_endpoint_lemma s.A0_14 s.A1_14 QScale 61184 100000 s.y_lo s.y_hi y hlo hhi hd14.1 hd14.2
    | tail _ htl =>
      exact ih hd.sb h.2 htl

def certSegments : List CertSeg := [
  ⟨-1000000000000000, -720000000000000, 580000000000000, 1000000000000000, 1119688472573765, 1515725537278529, 1122323895566282, 1483761217046748⟩,
  ⟨-720000000000000, -526666666666666, 289999999999999, 580000000000000, 1210207892503571, 1311542478954443, 1206522507058279, 1293910395483571⟩,
  ⟨-526666666666666, -478333333333332, 217499999999998, 289999999999999, 1220923098700253, 1276979659348091, 1216441802199602, 1261808596423433⟩,
  ⟨-478333333333332, -454166666666665, 181249999999997, 217499999999998, 1224949899745064, 1258129882678680, 1220165031656218, 1244362596847439⟩,
  ⟨-454166666666665, -442083333333332, 163124999999998, 181249999999998, 1226653557720585, 1248945180702260, 1221739338381014, 1235866411340956⟩,
  ⟨-442083333333332, -436041666666665, 154062499999997, 163124999999998, 1227430484313186, 1244410540772010, 1222457070772060, 1231672809393932⟩,
  ⟨-436041666666665, -433020833333332, 149531249999998, 154062499999998, 1227800520175573, 1242157375438664, 1222798864986483, 1229589372334121⟩,
  ⟨-433020833333332, -429999999999999, 144999999999998, 149531249999998, 1228158381142743, 1239936544249525, 1223129382455025, 1227535713484791⟩,
  ⟨-429999999999999, -423958333333332, 135937499999998, 144999999999999, 1228837900940998, 1235222819865151, 1223756893662548, 1223181297114717⟩,
  ⟨-423958333333332, -420937499999998, 131406249999997, 135937499999998, 1229159717950302, 1232975483591946, 1224054037728299, 1221104373199195⟩,
  ⟨-420937499999998, -417916666666665, 126874999999997, 131406249999997, 1229469676467109, 1230670780021455, 1224340205745712, 1218975449302605⟩,
  ⟨-417916666666665, -414895833333331, 122343749999996, 126874999999998, 1229767852587115, 1228373775361466, 1224615470048984, 1216853834409146⟩,
  ⟨-414895833333331, -411874999999998, 117812499999997, 122343749999997, 1230054321248391, 1225962844613359, 1224879901878428, 1214628658137834⟩,
  ⟨-411874999999998, -405833333333332, 108749999999998, 117812499999997, 1230592430285550, 1221308658044988, 1225376547728084, 1210332006799443⟩,
  ⟨-405833333333332, -393749999999999, 90624999999998, 108749999999998, 1231531332495365, 1212084793533807, 1226242867517183, 1201819098529375⟩,
  ⟨-393749999999999, -381666666666666, 72499999999999, 90624999999999, 1232290797314416, 1203166275319074, 1226943363853009, 1193588892785621⟩,
  ⟨-381666666666666, -357499999999999, 36249999999998, 72499999999999, 1233287806119482, 1185250351189754, 1227862486590141, 1177069133004364⟩,
  ⟨-357499999999999, -333333333333333, 0, 36249999999999, 1233613941102386, 1168134365730185, 1228162949143330, 1161294517579672⟩
]

/-- Pure kernel-checked certificate chain covering [-1, -1/3] with zero gaps (0 native_decide). -/
theorem cert_contiguous_cover : checkChain (-QScale) certSegments = true := by
  decide

/-- Certified d = 1 ([APS25]+[BBKL26]) bound alpha >= 61480/100000 across every segment and y in [y_lo, y_hi]. -/
theorem cert_d1_every_segment_valid (s : CertSeg) (hmem : s ∈ certSegments) (y : Int)
    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :
    2 * 61480 * QScale * (QScale + y) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * y) :=
  checkChain_d1_sound (-QScale) certSegments cert_contiguous_cover s hmem y hlo hhi

/-- Certified d = 14/15 ([GSS25]) bound alpha >= 61184/100000 across every segment and y in [y_lo, y_hi]. -/
theorem cert_d14_every_segment_valid (s : CertSeg) (hmem : s ∈ certSegments) (y : Int)
    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :
    2 * 61184 * QScale * (QScale + y) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * y) :=
  checkChain_d14_sound (-QScale) certSegments cert_contiguous_cover s hmem y hlo hhi

/-- Certified middle regime s in [-1/3, 0] for d = 1: alpha >= 61480/100000. -/
theorem cert_middle_d1 (x : Int) (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ QScale) :
    61480 * QScale * QScale * (QScale + 3 * x) ≤ 100000 * (QScale * QScale * QScale + MuD1 * C2C1Lo * x) :=
  middle_s_regime_exact QScale C2C1Lo MuD1 61480 100000 x (by decide) hx0 hx3 (by decide) (by decide)

/-- Certified middle regime s in [-1/3, 0] for d = 14/15: alpha >= 61184/100000. -/
theorem cert_middle_d14 (x : Int) (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ QScale) :
    61184 * QScale * QScale * (QScale + 3 * x) ≤ 100000 * (QScale * QScale * QScale + MuD14 * C2C1Lo * x) :=
  middle_s_regime_exact QScale C2C1Lo MuD14 61184 100000 x (by decide) hx0 hx3 (by decide) (by decide)

/-- Certified positive regime s in [0, 1/3) for d = 1: alpha >= 61480/100000. -/
theorem cert_positive_d1 (s F : Int) (hs0 : 0 ≤ s) (hF : F ≤ s) (hs3 : 3 * s < QScale) :
    61480 * (QScale - 3 * s) ≤ 100000 * (QScale - F) :=
  positive_s_regime QScale s F 61480 100000 hs0 hF hs3 (by decide) (by decide)

/-- Certified positive regime s in [0, 1/3) for d = 14/15: alpha >= 61184/100000. -/
theorem cert_positive_d14 (s F : Int) (hs0 : 0 ≤ s) (hF : F ≤ s) (hs3 : 3 * s < QScale) :
    61184 * (QScale - 3 * s) ≤ 100000 * (QScale - F) :=
  positive_s_regime QScale s F 61184 100000 hs0 hF hs3 (by decide) (by decide)

end QmcBlochBall
