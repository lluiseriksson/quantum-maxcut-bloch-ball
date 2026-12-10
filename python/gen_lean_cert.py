#!/usr/bin/env python3
"""
gen_lean_cert.py
Zero-float generator converting the 18-segment cert_final.json into the standalone
Init-only Lean 4.36.0 certificate module `lean/QmcBlochBall/CertifiedBounds.lean`.
"""
import json
import os
import sys


Q = 10**15
C_NUM = 999
D_DEN = 1049


def floor_div(a: int, b: int) -> int:
    return a // b


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def main() -> int:
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(repo_root, "cert_final.json")
    out_path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(repo_root, "lean", "QmcBlochBall", "CertifiedBounds.lean")

    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    C1_lo = int(cert["C_lo"][0])
    c2_lo = floor_div(C_NUM * C_NUM * Q, D_DEN * D_DEN)
    c2_C1_lo = floor_div(c2_lo * C1_lo, Q)

    segs = []
    for s in cert["segments"]:
        sa = int(s["sa"])
        sb = int(s["sb"])
        y_lo = max(0, floor_div(-(Q + 3 * sb), 2))
        y_hi = ceil_div(-(Q + 3 * sa), 2)
        segs.append({
            "sa": sa, "sb": sb, "y_lo": y_lo, "y_hi": y_hi,
            "A0_1": int(s["A0_1"]), "A1_1": int(s["A1_1"]),
            "A0_14": int(s["A0_14"]), "A1_14": int(s["A1_14"]),
        })

    lines = [
        "/-",
        "  QmcBlochBall.CertifiedBounds",
        "  Auto-generated from cert_final.json (0 Mathlib, 0 sorry, 0 native_decide).",
        "  Kernel-verifies all 18 contiguous segments covering [-1, -1/3] via",
        "  mobius_endpoint_lemma, plus [-1/3, 0] via middle_s_regime_exact",
        "  and [0, 1/3) via positive_s_regime, for Pythagorean c = 999/1049:",
        "    - d = 1     ([APS25]+[BBKL26], mu = 9/10)    : alpha >= 61480 / 100000 = 0.61480",
        "    - d = 14/15 ([GSS25],          mu = 879/1000): alpha >= 61184 / 100000 = 0.61184",
        "-/",
        "import QmcBlochBall.MatchingReduction",
        "",
        "namespace QmcBlochBall",
        "",
        "def QScale   : Int := 1000000000000000",
        "def MuD1     : Int :=  900000000000000",
        "def MuD14    : Int :=  879000000000000",
        f"def C2C1Lo   : Int := {c2_C1_lo}",
        "",
        "structure CertSeg where",
        "  sa    : Int",
        "  sb    : Int",
        "  y_lo  : Int",
        "  y_hi  : Int",
        "  A0_1  : Int",
        "  A1_1  : Int",
        "  A0_14 : Int",
        "  A1_14 : Int",
        "  deriving Repr",
        "",
        "def checkSegD1 (s : CertSeg) : Bool :=",
        "  decide (2 * 61480 * QScale * (QScale + s.y_lo) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * s.y_lo)) &&",
        "  decide (2 * 61480 * QScale * (QScale + s.y_hi) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * s.y_hi))",
        "",
        "def checkSegD14 (s : CertSeg) : Bool :=",
        "  decide (2 * 61184 * QScale * (QScale + s.y_lo) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * s.y_lo)) &&",
        "  decide (2 * 61184 * QScale * (QScale + s.y_hi) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * s.y_hi))",
        "",
        "def checkSegOrder (s : CertSeg) : Bool :=",
        "  decide (s.sa < s.sb) && decide (0 ≤ s.y_lo) && decide (s.y_lo ≤ s.y_hi)",
        "",
        "def checkChain (prevSb : Int) : List CertSeg → Bool",
        "  | [] => decide (-QScale ≤ 3 * prevSb)",
        "  | s :: rest => decide (s.sa = prevSb) && checkSegOrder s && checkSegD1 s && checkSegD14 s && checkChain s.sb rest",
        "",
        "theorem checkChain_d1_sound (prevSb : Int) (segs : List CertSeg)",
        "    (h : checkChain prevSb segs = true) (s : CertSeg) (hmem : s ∈ segs) (y : Int)",
        "    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :",
        "    2 * 61480 * QScale * (QScale + y) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * y) := by",
        "  induction segs generalizing prevSb with",
        "  | nil => cases hmem",
        "  | cons hd tl ih =>",
        "    unfold checkChain at h",
        "    simp only [Bool.and_eq_true] at h",
        "    cases hmem with",
        "    | head =>",
        "      have hd1 : checkSegD1 s = true := h.1.1.2",
        "      unfold checkSegD1 at hd1",
        "      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd1",
        "      exact mobius_endpoint_lemma s.A0_1 s.A1_1 QScale 61480 100000 s.y_lo s.y_hi y hlo hhi hd1.1 hd1.2",
        "    | tail _ htl =>",
        "      exact ih hd.sb h.2 htl",
        "",
        "theorem checkChain_d14_sound (prevSb : Int) (segs : List CertSeg)",
        "    (h : checkChain prevSb segs = true) (s : CertSeg) (hmem : s ∈ segs) (y : Int)",
        "    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :",
        "    2 * 61184 * QScale * (QScale + y) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * y) := by",
        "  induction segs generalizing prevSb with",
        "  | nil => cases hmem",
        "  | cons hd tl ih =>",
        "    unfold checkChain at h",
        "    simp only [Bool.and_eq_true] at h",
        "    cases hmem with",
        "    | head =>",
        "      have hd14 : checkSegD14 s = true := h.1.2",
        "      unfold checkSegD14 at hd14",
        "      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd14",
        "      exact mobius_endpoint_lemma s.A0_14 s.A1_14 QScale 61184 100000 s.y_lo s.y_hi y hlo hhi hd14.1 hd14.2",
        "    | tail _ htl =>",
        "      exact ih hd.sb h.2 htl",
        "",
        "def certSegments : List CertSeg := [",
    ]
    for idx, s in enumerate(segs):
        comma = "," if idx + 1 < len(segs) else ""
        lines.append(
            f"  ⟨{s['sa']}, {s['sb']}, {s['y_lo']}, {s['y_hi']}, "
            f"{s['A0_1']}, {s['A1_1']}, {s['A0_14']}, {s['A1_14']}⟩{comma}"
        )
    lines.extend([
        "]",
        "",
        "/-- Pure kernel-checked certificate chain covering [-1, -1/3] with zero gaps (0 native_decide). -/",
        "theorem cert_contiguous_cover : checkChain (-QScale) certSegments = true := by",
        "  decide",
        "",
        "/-- Certified d = 1 ([APS25]+[BBKL26]) bound alpha >= 61480/100000 across every segment and y in [y_lo, y_hi]. -/",
        "theorem cert_d1_every_segment_valid (s : CertSeg) (hmem : s ∈ certSegments) (y : Int)",
        "    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :",
        "    2 * 61480 * QScale * (QScale + y) ≤ 100000 * (s.A0_1 * QScale + s.A1_1 * y) :=",
        "  checkChain_d1_sound (-QScale) certSegments cert_contiguous_cover s hmem y hlo hhi",
        "",
        "/-- Certified d = 14/15 ([GSS25]) bound alpha >= 61184/100000 across every segment and y in [y_lo, y_hi]. -/",
        "theorem cert_d14_every_segment_valid (s : CertSeg) (hmem : s ∈ certSegments) (y : Int)",
        "    (hlo : s.y_lo ≤ y) (hhi : y ≤ s.y_hi) :",
        "    2 * 61184 * QScale * (QScale + y) ≤ 100000 * (s.A0_14 * QScale + s.A1_14 * y) :=",
        "  checkChain_d14_sound (-QScale) certSegments cert_contiguous_cover s hmem y hlo hhi",
        "",
        "/-- Certified middle regime s in [-1/3, 0] for d = 1: alpha >= 61480/100000. -/",
        "theorem cert_middle_d1 (x : Int) (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ QScale) :",
        "    61480 * QScale * QScale * (QScale + 3 * x) ≤ 100000 * (QScale * QScale * QScale + MuD1 * C2C1Lo * x) :=",
        "  middle_s_regime_exact QScale C2C1Lo MuD1 61480 100000 x (by decide) hx0 hx3 (by decide) (by decide)",
        "",
        "/-- Certified middle regime s in [-1/3, 0] for d = 14/15: alpha >= 61184/100000. -/",
        "theorem cert_middle_d14 (x : Int) (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ QScale) :",
        "    61184 * QScale * QScale * (QScale + 3 * x) ≤ 100000 * (QScale * QScale * QScale + MuD14 * C2C1Lo * x) :=",
        "  middle_s_regime_exact QScale C2C1Lo MuD14 61184 100000 x (by decide) hx0 hx3 (by decide) (by decide)",
        "",
        "/-- Certified positive regime s in [0, 1/3) for d = 1: alpha >= 61480/100000. -/",
        "theorem cert_positive_d1 (s F : Int) (hs0 : 0 ≤ s) (hF : F ≤ s) (hs3 : 3 * s < QScale) :",
        "    61480 * (QScale - 3 * s) ≤ 100000 * (QScale - F) :=",
        "  positive_s_regime QScale s F 61480 100000 hs0 hF hs3 (by decide) (by decide)",
        "",
        "/-- Certified positive regime s in [0, 1/3) for d = 14/15: alpha >= 61184/100000. -/",
        "theorem cert_positive_d14 (s F : Int) (hs0 : 0 ≤ s) (hF : F ≤ s) (hs3 : 3 * s < QScale) :",
        "    61184 * (QScale - 3 * s) ≤ 100000 * (QScale - F) :=",
        "  positive_s_regime QScale s F 61184 100000 hs0 hF hs3 (by decide) (by decide)",
        "",
        "end QmcBlochBall",
        "",
    ])
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))
    print(f"Generated {out_path} ({len(segs)} segments, C2C1Lo={c2_C1_lo})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
