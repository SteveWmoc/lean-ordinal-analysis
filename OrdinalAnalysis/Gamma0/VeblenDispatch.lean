import OrdinalAnalysis.Gamma0.VeblenLimitIndexSequence
import OrdinalAnalysis.Gamma0.OmegaPowSuccessorSequence

/-!
# Choosing a fundamental sequence for a Veblen term

Inspect the argument first. A limit argument uses continuity even if the
index is also a limit. Otherwise inspect the index. The recursive inputs
are functions so an unused child sequence need never be constructed.
-/

namespace OrdinalAnalysis.G0

private theorem viewZeroEq {a : G0} (h : successorView a = .zero) : a = zero := by
  apply eval_injective
  rw [eval_zero]
  simpa only [h, SuccessorView.Satisfies] using successorView_has_prop a

private theorem viewPredEq {a p : G0} (h : successorView a = .succ p) :
    predecessor? a = some p := by
  simp only [predecessor?, h]

/-- All Veblen cases except φ₀(0) = 1, which is a successor. -/
def veblenLimitOfViews (index arg : G0) (hne : index ≠ zero ∨ arg ≠ zero)
    (atIndex : successorView index = .limit → LimitSequenceData index)
    (atArg : successorView arg = .limit → LimitSequenceData arg) :
    LimitSequenceData (veblen index arg) := by
  cases ha : successorView arg with
  | limit => exact (atArg ha).veblenRight index
  | zero =>
    have heq := viewZeroEq ha
    subst arg
    cases hi : successorView index with
    | zero => exact False.elim (hne.elim (fun h => h (viewZeroEq hi)) (fun h => h rfl))
    | succ lower => exact veblenZeroLimitSequenceData (viewPredEq hi)
    | limit => exact (atIndex hi).veblenIndexZero
  | succ beta =>
    cases hi : successorView index with
    | zero =>
      have heq := viewZeroEq hi
      subst index
      exact omegaPowSuccLimitSequenceData (viewPredEq ha)
    | succ lower => exact veblenSuccLimitSequenceData (viewPredEq hi) (viewPredEq ha)
    | limit => exact (atIndex hi).veblenIndexSucc (viewPredEq ha)

theorem isSuccLimit_of_viewLimit {a : G0} (h : successorView a = .limit) :
    Order.IsSuccLimit (eval a) := by
  simpa only [h, SuccessorView.Satisfies] using successorView_has_prop a

/-- Accept the same semantic child suppliers as classifier construction. -/
def veblenLimitOfChildren (index arg : G0) (hne : index ≠ zero ∨ arg ≠ zero)
    (atIndex : Order.IsSuccLimit (eval index) → LimitSequenceData index)
    (atArg : Order.IsSuccLimit (eval arg) → LimitSequenceData arg) :
    LimitSequenceData (veblen index arg) :=
  veblenLimitOfViews index arg hne
    (fun h => atIndex (isSuccLimit_of_viewLimit h))
    (fun h => atArg (isSuccLimit_of_viewLimit h))

end OrdinalAnalysis.G0
