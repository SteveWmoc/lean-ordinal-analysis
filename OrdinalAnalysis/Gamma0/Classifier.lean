import OrdinalAnalysis.Gamma0.Predecessor
import OrdinalAnalysis.Gamma0.LimitSequence

/-!
# From certified Γ₀ shapes to generic classification

The local interface needs a sequence only if the input is a limit.
A recursive sequence algorithm can therefore reuse the existing shape
decision and predecessor without re-proving either branch.
-/

namespace OrdinalAnalysis.G0

/-- Complete a certified shape, requesting sequence data only at a limit. -/
def SuccessorView.complete {a : G0}
    (supply : Order.IsSuccLimit (eval a) → LimitSequenceData a) :
    (v : SuccessorView) → v.Satisfies a → ClassificationResult G0
  | .zero, _ => .zero
  | .succ p, _ => .succ p
  | .limit, h => .limit (supply h).seq

theorem SuccessorView.complete_satisfies {a : G0}
    (supply : Order.IsSuccLimit (eval a) → LimitSequenceData a)
    (v : SuccessorView) (h : v.Satisfies a) :
    (v.complete supply h).Satisfies notationSystem a := by
  cases v with
  | zero => exact h
  | succ p => exact h
  | limit => exact (supply h).satisfies

/-- Classify one input using a local sequence construction. -/
def classifyWith (a : G0)
    (supply : Order.IsSuccLimit (eval a) → LimitSequenceData a) :
    ClassificationResult G0 :=
  (successorView a).complete supply (successorView_has_prop a)

theorem classifyWith_satisfies (a : G0)
    (supply : Order.IsSuccLimit (eval a) → LimitSequenceData a) :
    (classifyWith a supply).Satisfies notationSystem a :=
  SuccessorView.complete_satisfies supply _ (successorView_has_prop a)

/-- Package any total supply of certified limit sequences as a classifier. -/
def classifierOfLimitSequences
    (supply : ∀ a : G0, Order.IsSuccLimit (eval a) → LimitSequenceData a) :
    OrdinalClassifier notationSystem where
  classify a := classifyWith a (supply a)
  satisfies a := classifyWith_satisfies a (supply a)

end OrdinalAnalysis.G0
