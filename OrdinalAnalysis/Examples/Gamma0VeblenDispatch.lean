import OrdinalAnalysis.Gamma0.VeblenDispatch
import OrdinalAnalysis.Gamma0.OmegaMultipleSequence

namespace OrdinalAnalysis.Examples.VeblenDispatch

open G0

private def atZero (h : successorView G0.zero = .limit) : LimitSequenceData G0.zero :=
  False.elim ((show successorView G0.zero ≠ .limit by native_decide) h)

private def atOne (h : successorView G0.one = .limit) : LimitSequenceData G0.one :=
  False.elim ((show successorView G0.one ≠ .limit by native_decide) h)

private def atOmega (_ : successorView (omegaMultiple 1) = .limit) :
    LimitSequenceData (omegaMultiple 1) :=
  omegaMultipleLimitSequenceData 0

example : (veblenLimitOfViews G0.one G0.zero (by native_decide)
    atOne atZero).seq 2 = G0.omega := by
  native_decide

example : (veblenLimitOfViews (omegaMultiple 1) G0.zero (by native_decide)
    atOmega atZero).seq 1 = G0.epsilonZero := by
  native_decide

example : (veblenLimitOfViews G0.zero G0.one (by native_decide)
    atZero atOne).seq 3 = G0.ofNat 3 := by
  native_decide

example : (veblenLimitOfViews G0.one G0.one (by native_decide)
    atOne atOne).seq 0 = G0.successor G0.epsilonZero := by
  native_decide

example : (veblenLimitOfViews (omegaMultiple 1) G0.one (by native_decide)
    atOmega atOne).seq 0 = G0.veblen G0.zero (G0.successor (G0.veblen (omegaMultiple 1) G0.zero)) := by
  native_decide

example : (veblenLimitOfViews (omegaMultiple 1) (omegaMultiple 1) (by native_decide)
    atOmega atOmega).seq 1 = G0.veblen (omegaMultiple 1) G0.one := by
  native_decide

end OrdinalAnalysis.Examples.VeblenDispatch
