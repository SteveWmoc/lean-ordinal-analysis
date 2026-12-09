import OrdinalAnalysis.Gamma0.SumSequence
import OrdinalAnalysis.Gamma0.OmegaMultipleSequence
import OrdinalAnalysis.Gamma0.VeblenLimitIndexSequence

/-!
# Executable sum and coefficient sequence examples
-/

namespace OrdinalAnalysis
namespace Examples

open Ordinal

private def omegaData : G0.LimitSequenceData (G0.omegaMultiple 1) :=
  G0.omegaMultipleLimitSequenceData 0

private theorem epsilonArgLt :
    G0.eval G0.zero < Ordinal.veblen (G0.eval G0.one) (G0.eval G0.zero) := by
  rw [G0.eval_zero]
  exact Ordinal.veblen_pos

private theorem omegaTailLt :
    G0.eval (G0.omegaMultiple 1) <
      Ordinal.veblen (G0.eval G0.one) (G0.eval G0.zero) := by
  have h : G0.omegaMultiple 1 < G0.veblen G0.one G0.zero := by native_decide
  simpa only [G0.eval_veblen] using (G0.lt_iff_eval_lt _ _).1 h

private def epsilonPlusOmegaData :
    G0.LimitSequenceData
      (G0.blockWithTail G0.one G0.zero 0 (G0.omegaMultiple 1)
        epsilonArgLt omegaTailLt) :=
  omegaData.prependBlock G0.one G0.zero 0 epsilonArgLt omegaTailLt

-- ε₀ + ω is approached by ε₀ + n.
example : epsilonPlusOmegaData.seq 0 = G0.epsilonZero := by native_decide
example : epsilonPlusOmegaData.seq 1 = G0.successor G0.epsilonZero := by native_decide
example : epsilonPlusOmegaData.seq 2 < epsilonPlusOmegaData.seq 3 := by native_decide

example :
    (⨆ n, G0.eval (epsilonPlusOmegaData.seq n)) =
      G0.eval (G0.blockWithTail G0.one G0.zero 0 (G0.omegaMultiple 1)
        epsilonArgLt omegaTailLt) :=
  epsilonPlusOmegaData.iSup_eval

private theorem omegaArgLt :
    G0.eval G0.one < Ordinal.veblen (G0.eval G0.zero) (G0.eval G0.one) := by
  simpa only [G0.eval_one, G0.eval_zero, Ordinal.veblen_zero_apply, opow_one]
    using Ordinal.one_lt_omega0

private theorem omegaEq :
    G0.omegaMultiple 1 = G0.veblen G0.zero G0.one := by native_decide

private def omegaPrincipalData : G0.LimitSequenceData (G0.veblen G0.zero G0.one) :=
  omegaEq ▸ omegaData

private def twiceOmegaData :
    G0.LimitSequenceData (G0.veblenMulNat G0.zero G0.one 2) :=
  omegaPrincipalData.veblenCoefficient 0 omegaArgLt

-- ω · 2 is approached by ω + n; the general coefficient rule also works
-- for arbitrary principal limits, not only ω.
example : twiceOmegaData.seq 0 = G0.omega := by native_decide
example : twiceOmegaData.seq 3 = G0.omegaMulAddNat 1 3 := by native_decide
example : twiceOmegaData.seq 3 < G0.omegaMultiple 2 := by native_decide

example :
    (⨆ n, G0.eval (twiceOmegaData.seq n)) =
      G0.eval (G0.veblenMulNat G0.zero G0.one 2) :=
  twiceOmegaData.iSup_eval

private theorem onePred : G0.predecessor? G0.one = some G0.zero := by native_decide

private def epsilonData : G0.LimitSequenceData (G0.veblen G0.one G0.zero) :=
  G0.veblenZeroLimitSequenceData onePred

private def threeEpsilonData :
    G0.LimitSequenceData (G0.veblenMulNat G0.one G0.zero 3) :=
  epsilonData.veblenCoefficient 1 epsilonArgLt

example : threeEpsilonData.seq 0 = G0.veblenMulNat G0.one G0.zero 2 := by native_decide
example : threeEpsilonData.seq 1 = G0.successor (G0.veblenMulNat G0.one G0.zero 2) := by
  native_decide

example {index arg : G0} (data : G0.LimitSequenceData (G0.veblen index arg))
    (k : Nat) (harg : G0.eval arg < Ordinal.veblen (G0.eval index) (G0.eval arg)) :
    (ClassificationResult.limit (data.veblenCoefficient k harg).seq).Satisfies
      G0.notationSystem (G0.veblenMulNat index arg k.succ.succ) :=
  (data.veblenCoefficient k harg).satisfies

end Examples
end OrdinalAnalysis
