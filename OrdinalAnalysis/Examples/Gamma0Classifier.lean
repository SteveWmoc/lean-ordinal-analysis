import OrdinalAnalysis.Gamma0.Classifier
import OrdinalAnalysis.Gamma0.OmegaMultipleSequence

namespace OrdinalAnalysis.Examples

-- No global sequence algorithm is needed to classify ω.
private def classifyOmega : ClassificationResult G0 :=
  G0.classifyWith (G0.omegaMultiple 1) (fun _ => G0.omegaMultipleLimitSequenceData 0)

example : classifyOmega.Satisfies G0.notationSystem (G0.omegaMultiple 1) :=
  G0.classifyWith_satisfies _ (fun _ => G0.omegaMultipleLimitSequenceData 0)

private def sample : ClassificationResult G0 → Option G0
  | .limit seq => some (seq 3)
  | _ => none

example : sample classifyOmega = some ((G0.omegaMultipleLimitSequenceData 0).seq 3) := by
  native_decide

example (a p : G0) (h : G0.eval a = Order.succ (G0.eval p))
    (supply : Order.IsSuccLimit (G0.eval a) → G0.LimitSequenceData a) :
    (G0.SuccessorView.succ p).complete supply h = .succ p := rfl

example (a : G0) (h : G0.eval a = 0)
    (supply : Order.IsSuccLimit (G0.eval a) → G0.LimitSequenceData a) :
    G0.SuccessorView.zero.complete supply h = .zero := rfl

end OrdinalAnalysis.Examples
