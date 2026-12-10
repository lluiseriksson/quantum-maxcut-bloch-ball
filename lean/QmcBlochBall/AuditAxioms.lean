/-
  QmcBlochBall.AuditAxioms
  Prints axioms for every main theorem in the QmcBlochBall library.
  Expected output: ONLY standard Lean axioms (propext, Classical.choice, Quot.sound)
  or empty axiom list — strictly ZERO `sorryAx` and ZERO `Lean.ofReduceBool`.
-/
import QmcBlochBall

#print axioms QmcBlochBall.primal_sos_identity
#print axioms QmcBlochBall.primal_psd
#print axioms QmcBlochBall.dual_arrow_sos_identity
#print axioms QmcBlochBall.dual_arrow_psd_branch2
#print axioms QmcBlochBall.dual_arrow_psd_branch1
#print axioms QmcBlochBall.equal_norm_beats_almps25
#print axioms QmcBlochBall.equal_norm_beats_almps25_nonneg
#print axioms QmcBlochBall.mobius_endpoint_lemma
#print axioms QmcBlochBall.positive_s_regime
#print axioms QmcBlochBall.middle_s_regime_exact
#print axioms QmcBlochBall.matching_gain_branch1_nonneg
#print axioms QmcBlochBall.matching_gain_branch2_nonneg
#print axioms QmcBlochBall.cert_contiguous_cover
#print axioms QmcBlochBall.cert_d1_every_segment_valid
#print axioms QmcBlochBall.cert_d14_every_segment_valid
#print axioms QmcBlochBall.cert_middle_d1
#print axioms QmcBlochBall.cert_middle_d14
#print axioms QmcBlochBall.cert_positive_d1
#print axioms QmcBlochBall.cert_positive_d14
