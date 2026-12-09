import OrdinalAnalysis.Gamma0.VeblenLimitIndexSequence
import OrdinalAnalysis.Gamma0.OmegaMultipleSequence

/-!
# Limit-index Veblen examples

The index ω is approached by finite indices. The zero and successor
argument rules use the same certified sequence of indices.
-/

namespace OrdinalAnalysis
namespace Examples

open Ordinal

private def omegaIndexData : G0.LimitSequenceData (G0.omegaMultiple 1) :=
  G0.omegaMultipleLimitSequenceData 0

-- φ_ω(0) is approached by 1, ε₀, φ₂(0), ...
example : omegaIndexData.veblenIndexZero.seq 0 = G0.one := by native_decide
example : omegaIndexData.veblenIndexZero.seq 1 = G0.epsilonZero := by native_decide
example : omegaIndexData.veblenIndexZero.seq 2 =
    G0.veblen (G0.ofNat 2) G0.zero := by native_decide
example : omegaIndexData.veblenIndexZero.seq 2 <
    G0.veblen (G0.omegaMultiple 1) G0.zero := by native_decide

-- φ_ω(1) is approached from above the preceding common fixed point.
private theorem onePred : G0.predecessor? G0.one = some G0.zero := by
  native_decide

example : (omegaIndexData.veblenIndexSucc onePred).seq 0 =
    G0.veblen G0.zero (G0.successor (G0.veblen (G0.omegaMultiple 1) G0.zero)) := by
  native_decide

example : (omegaIndexData.veblenIndexSucc onePred).seq 0 <
    (omegaIndexData.veblenIndexSucc onePred).seq 1 := by native_decide

example : (omegaIndexData.veblenIndexSucc onePred).seq 1 <
    G0.veblen (G0.omegaMultiple 1) G0.one := by native_decide

example :
    (⨆ n, G0.eval (omegaIndexData.veblenIndexZero.seq n)) =
      G0.eval (G0.veblen (G0.omegaMultiple 1) G0.zero) :=
  omegaIndexData.veblenIndexZero.iSup_eval

example :
    (⨆ n, G0.eval ((omegaIndexData.veblenIndexSucc onePred).seq n)) =
      G0.eval (G0.veblen (G0.omegaMultiple 1) G0.one) :=
  (omegaIndexData.veblenIndexSucc onePred).iSup_eval

-- Limit arguments already use fixed-index continuity, even at limit indices.
example : G0.LimitSequenceData (G0.veblen (G0.omegaMultiple 1) (G0.omegaMultiple 1)) :=
  omegaIndexData.veblenRight (G0.omegaMultiple 1)

example {index arg beta : G0} (data : G0.LimitSequenceData index)
    (ha : G0.predecessor? arg = some beta) :
    (ClassificationResult.limit (data.veblenIndexSucc ha).seq).Satisfies
      G0.notationSystem (G0.veblen index arg) :=
  (data.veblenIndexSucc ha).satisfies

end Examples
end OrdinalAnalysis
