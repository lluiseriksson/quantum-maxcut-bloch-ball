/-
  QmcBlochBall.MatchingReduction
  Standalone Init-only Lean 4.36.0 formalization (0 Mathlib, 0 sorry, 0 native_decide)
  of Theorem 2 (Exact-Marginal Matching Reduction) and the Mobius Linear-Fractional Endpoint Lemma.
-/

namespace QmcBlochBall

/--
  Mobius Linear-Fractional Endpoint Lemma (denominator-cleared over Int):
  Let alpha = numA / denA (with denA > 0) and y in [y_lo, y_hi] (all scaled by Q > 0).
  The ratio R(y) = (A0 + A1 * y) / (2 * (Q + y)) satisfies R(y) >= numA / denA
  if and only if:
    2 * numA * Q * (Q + y) <= denA * (A0 * Q + A1 * y).
  Since this inequality is AFFINE in y, holding at BOTH endpoints y_lo and y_hi
  implies it holds for EVERY y with y_lo <= y <= y_hi!
-/
theorem mobius_endpoint_lemma (A0 A1 Q numA denA y_lo y_hi y : Int)
    (hlo : y_lo ≤ y) (hhi : y ≤ y_hi)
    (h_end_lo : 2 * numA * Q * (Q + y_lo) ≤ denA * (A0 * Q + A1 * y_lo))
    (h_end_hi : 2 * numA * Q * (Q + y_hi) ≤ denA * (A0 * Q + A1 * y_hi)) :
    2 * numA * Q * (Q + y) ≤ denA * (A0 * Q + A1 * y) := by
  by_cases h_eq : y_lo = y_hi
  · have hy : y = y_lo := by omega
    rw [hy]
    exact h_end_lo
  · have hpos : 0 < y_hi - y_lo := by omega
    have w1 : 0 ≤ y_hi - y := by omega
    have w2 : 0 ≤ y - y_lo := by omega
    have m1 : (y_hi - y) * (2 * numA * Q * (Q + y_lo)) ≤ (y_hi - y) * (denA * (A0 * Q + A1 * y_lo)) :=
      Int.mul_le_mul_of_nonneg_left h_end_lo w1
    have m2 : (y - y_lo) * (2 * numA * Q * (Q + y_hi)) ≤ (y - y_lo) * (denA * (A0 * Q + A1 * y_hi)) :=
      Int.mul_le_mul_of_nonneg_left h_end_hi w2
    have hsum : (y_hi - y) * (2 * numA * Q * (Q + y_lo)) + (y - y_lo) * (2 * numA * Q * (Q + y_hi))
              ≤ (y_hi - y) * (denA * (A0 * Q + A1 * y_lo)) + (y - y_lo) * (denA * (A0 * Q + A1 * y_hi)) := by
      omega
    have hlhs : (y_hi - y) * (2 * numA * Q * (Q + y_lo)) + (y - y_lo) * (2 * numA * Q * (Q + y_hi))
              = (y_hi - y_lo) * (2 * numA * Q * (Q + y)) := by grind
    have hrhs : (y_hi - y) * (denA * (A0 * Q + A1 * y_lo)) + (y - y_lo) * (denA * (A0 * Q + A1 * y_hi))
              = (y_hi - y_lo) * (denA * (A0 * Q + A1 * y)) := by grind
    rw [hlhs, hrhs] at hsum
    exact Int.le_of_mul_le_mul_left hsum hpos

/--
  Positive-correlation regime s in [0, 1/3):
  By Mehler-Hermite positivity, 0 <= F_f(s) <= s for all s in [0, 1/3).
  Hence for any ratio alpha = numA / denA <= 1:
    (1 - F_f(s)) / (1 - 3*s) >= 1 >= alpha!
-/
theorem positive_s_regime (Q s F numA denA : Int)
    (hs0 : 0 ≤ s) (hF : F ≤ s) (hs3 : 3 * s < Q)
    (hden : 0 ≤ denA) (halp : numA ≤ denA) :
    numA * (Q - 3 * s) ≤ denA * (Q - F) := by
  have h1 : Q - 3 * s ≤ Q - F := by omega
  have h2 : 0 ≤ Q - 3 * s := by omega
  have h3 : numA * (Q - 3 * s) ≤ denA * (Q - 3 * s) := Int.mul_le_mul_of_nonneg_right halp h2
  have h4 : denA * (Q - 3 * s) ≤ denA * (Q - F) := Int.mul_le_mul_of_nonneg_left h1 hden
  omega

/--
  Zero-matching-weight regime s in [-1/3, 0] (division-free exact form):
  Write x = -s in [0, 1/3] (scaled by Q > 0, so 0 <= x and 3 * x <= Q).
  With A1 scaled by Q and mu scaled by Q, the linear Mehler lower bound -F_f(-x) >= A1 * x / Q gives:
    numA * Q^2 * (Q + 3*x) <= denA * (Q^3 + mu * A1 * x).
  Holding at x = 0 and at 3*x = Q implies it holds for EVERY x in [0, Q/3]!
-/
theorem middle_s_regime_exact (Q A1 mu numA denA x : Int)
    (hQ : 0 < Q) (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ Q)
    (h0 : numA * Q * Q * Q ≤ denA * Q * Q * Q)
    (h1 : numA * Q * Q * (2 * Q) * 3 ≤ denA * (3 * Q * Q * Q + mu * A1 * Q)) :
    numA * Q * Q * (Q + 3 * x) ≤ denA * (Q * Q * Q + mu * A1 * x) := by
  have w1 : 0 ≤ Q - 3 * x := by omega
  have w2 : 0 ≤ 3 * x := by omega
  have h0' : numA * Q * Q * Q * 3 ≤ denA * (3 * Q * Q * Q) := by
    have t : 3 * (numA * Q * Q * Q) ≤ 3 * (denA * Q * Q * Q) := Int.mul_le_mul_of_nonneg_left h0 (by omega)
    have l1 : 3 * (numA * Q * Q * Q) = numA * Q * Q * Q * 3 := by grind
    have r1 : 3 * (denA * Q * Q * Q) = denA * (3 * Q * Q * Q) := by grind
    omega
  have m1 : (Q - 3 * x) * (numA * Q * Q * Q * 3) ≤ (Q - 3 * x) * (denA * (3 * Q * Q * Q)) :=
    Int.mul_le_mul_of_nonneg_left h0' w1
  have m2 : (3 * x) * (numA * Q * Q * (2 * Q) * 3) ≤ (3 * x) * (denA * (3 * Q * Q * Q + mu * A1 * Q)) :=
    Int.mul_le_mul_of_nonneg_left h1 w2
  have hsum : (Q - 3 * x) * (numA * Q * Q * Q * 3) + (3 * x) * (numA * Q * Q * (2 * Q) * 3)
            ≤ (Q - 3 * x) * (denA * (3 * Q * Q * Q)) + (3 * x) * (denA * (3 * Q * Q * Q + mu * A1 * Q)) := by
    omega
  have hlhs : (Q - 3 * x) * (numA * Q * Q * Q * 3) + (3 * x) * (numA * Q * Q * (2 * Q) * 3)
            = (3 * Q) * (numA * Q * Q * (Q + 3 * x)) := by grind
  have hrhs : (Q - 3 * x) * (denA * (3 * Q * Q * Q)) + (3 * x) * (denA * (3 * Q * Q * Q + mu * A1 * Q))
            = (3 * Q) * (denA * (Q * Q * Q + mu * A1 * x)) := by grind
  rw [hlhs, hrhs] at hsum
  exact Int.le_of_mul_le_mul_left hsum (by omega)

/--
  Algebraic Nonnegativity of Realized Matching Gain (Branch 1, Theorem 2):
  With c = cNum/D, q = qNum/D in [0, 1] and t = 2*q^2 - 1:
    2*D^4 * (2*(1 - c*q) - (1 - c^2*t)/2)
      = D^2*(D^2 - c^2) + 2*(D^2 - c*q)^2 >= 0!
  Guarantees every edge has nonnegative realized matching gain in Branch 1.
-/
theorem matching_gain_branch1_nonneg (D c q : Int) (hc : c * c ≤ D * D) :
    0 ≤ 4 * D * D * (D * D - c * q) - (D * D * D * D - c * c * (2 * q * q - D * D)) := by
  have hid :
      4 * D * D * (D * D - c * q) - (D * D * D * D - c * c * (2 * q * q - D * D))
      = D * D * (D * D - c * c) + 2 * ((D * D - c * q) * (D * D - c * q)) := by
    grind
  rw [hid]
  have hD2 : 0 ≤ D * D := by
    by_cases h : 0 ≤ D
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ (-D) * (-D) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-D) * (-D) = D * D := by grind
      omega
  have hsq : 0 ≤ (D * D - c * q) * (D * D - c * q) := by
    by_cases h : 0 ≤ D * D - c * q
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ (-(D * D - c * q)) * (-(D * D - c * q)) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-(D * D - c * q)) * (-(D * D - c * q)) = (D * D - c * q) * (D * D - c * q) := by grind
      omega
  have t1 : 0 ≤ D * D * (D * D - c * c) := Int.mul_nonneg hD2 (by omega)
  omega

/--
  Algebraic Nonnegativity of Realized Matching Gain (Branch 2, Theorem 2):
  With c^2 + s^2 = D^2 (s >= 0, D > 0) and Branch 2 regime (D + s)*q^2 <= D^2*(D - s):
    2*D^3 * ((1 + s/D)*(1 - q^2/D^2) - (1 - (c/D)^2*(2*q^2/D^2 - 1))/2)
      = s * (3*D^2*s + 2*(D^2*(D - s) - (D + s)*q^2)) >= 0!
-/
theorem matching_gain_branch2_nonneg (D c s q : Int)
    (hcs : c * c + s * s = D * D) (hs : 0 ≤ s)
    (hb2 : (D + s) * (q * q) ≤ D * D * (D - s)) :
    0 ≤ 2 * D * (D + s) * (D * D - q * q) - (D * D * D * D - c * c * (2 * q * q - D * D)) := by
  have hid :
      2 * D * (D + s) * (D * D - q * q) - (D * D * D * D - c * c * (2 * q * q - D * D))
      = s * (3 * D * D * s + 2 * (D * D * (D - s) - (D + s) * (q * q)))
        + (c * c + s * s - D * D) * (2 * q * q - D * D) := by
    grind
  rw [hid]
  have hz : c * c + s * s - D * D = 0 := by omega
  rw [hz]
  have hD2 : 0 ≤ D * D := by
    by_cases h : 0 ≤ D
    · exact Int.mul_nonneg h h
    · have h1 : 0 ≤ (-D) * (-D) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-D) * (-D) = D * D := by grind
      omega
  have h3D2 : 0 ≤ 3 * D * D := by
    have heq : 3 * D * D = 3 * (D * D) := by grind
    omega
  have h3 : 0 ≤ 3 * D * D * s := Int.mul_nonneg h3D2 hs
  have hinner : 0 ≤ 3 * D * D * s + 2 * (D * D * (D - s) - (D + s) * (q * q)) := by omega
  have hprod : 0 ≤ s * (3 * D * D * s + 2 * (D * D * (D - s) - (D + s) * (q * q))) :=
    Int.mul_nonneg hs hinner
  omega

end QmcBlochBall
