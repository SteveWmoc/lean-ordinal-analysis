import OrdinalAnalysis.Gamma0.VeblenSuccessorSequence
import OrdinalAnalysis.Gamma0.VeblenLimitSequence

/-!
# Veblen sequences at limit indices

Given a certified increasing cofinal sequence of indices below λ, use
φ_(λ[n])(0) for φ_λ(0), and φ_(λ[n])(φ_λ(β)+1) for φ_λ(β+1).
Cofinality follows from the common-fixed-point construction: every finite
composition of lower Veblen functions is bounded by a sufficiently late
sequence term. Limit arguments use the existing `veblenRight` rule.
-/

namespace OrdinalAnalysis
namespace G0

open Ordinal Order

/-- Apply each index in a certified sequence to a fixed canonical seed. -/
def veblenIndexSequence {index : G0} (data : LimitSequenceData index)
    (seed : G0) (n : Nat) : G0 :=
  veblen (data.seq n) seed

@[simp]
theorem eval_veblenIndexSequence {index : G0} (data : LimitSequenceData index)
    (seed : G0) (n : Nat) :
    eval (veblenIndexSequence data seed n) =
      Ordinal.veblen (eval (data.seq n)) (eval seed) :=
  eval_veblen _ _

private theorem index_pos {index : G0} (data : LimitSequenceData index) :
    0 < eval index :=
  lt_of_le_of_lt zero_le ((lt_iff_eval_lt _ _).1 (data.lt 0))

private theorem positive_index_limit {index : G0} (data : LimitSequenceData index)
    (arg : G0) : IsSuccLimit (eval (veblen index arg)) := by
  rw [eval_veblen]
  have hfixed : ω ^ Ordinal.veblen (eval index) (eval arg) =
      Ordinal.veblen (eval index) (eval arg) := by
    simpa only [Ordinal.veblen_zero_apply] using
      Ordinal.veblen_veblen_of_lt (index_pos data) (eval arg)
  exact hfixed ▸ Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    (Ordinal.veblen_pos (o := eval index) (a := eval arg)).ne'

/-- Every finite composition of functions with indices below the limit
is bounded by a sufficiently late term. -/
private theorem foldr_le_indexSequence {index : G0} (data : LimitSequenceData index)
    (seed : G0) (l : List (Set.Iio (eval index))) :
    ∃ n, l.foldr (fun b => Ordinal.veblen b.1) (eval seed) ≤
      eval (veblenIndexSequence data seed n) := by
  induction l with
  | nil =>
      exact ⟨0, by
        simpa only [List.foldr_nil, eval_veblenIndexSequence] using
          Ordinal.right_le_veblen (eval (data.seq 0)) (eval seed)⟩
  | cons b l ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := data.cofinal b.1 b.2
      let k := max n m
      have hnk : eval (data.seq n) ≤ eval (data.seq k) :=
        eval_monotone (data.strictMono.monotone (le_max_left n m))
      have hmk : eval (data.seq m) ≤ eval (data.seq k) :=
        eval_monotone (data.strictMono.monotone (le_max_right n m))
      have hb : b.1 < eval (data.seq k) := hm.trans_le hmk
      have hle : l.foldr (fun b => Ordinal.veblen b.1) (eval seed) ≤
          Ordinal.veblen (eval (data.seq k)) (eval seed) := by
        rw [eval_veblenIndexSequence] at hn
        exact hn.trans (Ordinal.veblen_left_monotone (eval seed) hnk)
      refine ⟨k, ?_⟩
      rw [List.foldr_cons, eval_veblenIndexSequence]
      calc
        Ordinal.veblen b.1 (l.foldr (fun b => Ordinal.veblen b.1) (eval seed)) ≤
            Ordinal.veblen b.1 (Ordinal.veblen (eval (data.seq k)) (eval seed)) :=
          (Ordinal.veblen_right_strictMono b.1).monotone hle
        _ = _ := Ordinal.veblen_veblen_of_lt hb (eval seed)

/-- The shared certificate for zero and successor arguments. -/
private def indexSequenceData {index arg : G0} (data : LimitSequenceData index)
    (seed : G0)
    (hseed : ∀ n, eval seed < eval (veblenIndexSequence data seed n))
    (hbelow : eval seed < eval (veblen index arg))
    (htarget : eval (veblen index arg) =
      Ordinal.nfpFamily (fun b : Set.Iio (eval index) => Ordinal.veblen b.1)
        (eval seed)) : LimitSequenceData (veblen index arg) where
  seq := veblenIndexSequence data seed
  isSuccLimit := positive_index_limit data arg
  strictMono := by
    intro m n hmn
    apply (lt_iff_eval_lt _ _).2
    rw [eval_veblenIndexSequence, eval_veblenIndexSequence]
    apply Ordinal.veblen_lt_veblen_iff.2
    exact Or.inr (Or.inl ⟨
      (lt_iff_eval_lt _ _).1 (data.strictMono hmn),
      by simpa only [eval_veblenIndexSequence] using hseed n⟩)
  lt n := by
    apply (lt_iff_eval_lt _ _).2
    rw [eval_veblenIndexSequence, eval_veblen]
    apply Ordinal.veblen_lt_veblen_iff.2
    exact Or.inr (Or.inl ⟨(lt_iff_eval_lt _ _).1 (data.lt n),
      by simpa only [eval_veblen] using hbelow⟩)
  cofinal := by
    intro α hα
    rw [htarget] at hα
    obtain ⟨l, hl⟩ := Ordinal.lt_nfpFamily_iff.1 hα
    obtain ⟨n, hn⟩ := foldr_le_indexSequence data seed l
    exact ⟨n, hl.trans_le hn⟩

/-- Certified first common fixed point at a limit Veblen index. -/
def LimitSequenceData.veblenIndexZero {index : G0} (data : LimitSequenceData index) :
    LimitSequenceData (veblen index zero) :=
  indexSequenceData data zero
    (fun n => by
      rw [eval_veblenIndexSequence, eval_zero]
      exact Ordinal.veblen_pos)
    (by
      rw [eval_veblen, eval_zero]
      exact Ordinal.veblen_pos)
    (by
      simp only [eval_veblen, eval_zero,
        Ordinal.veblen_of_ne_zero (index_pos data).ne', Ordinal.derivFamily_zero])

/-- The seed just above the previous common fixed point. -/
def veblenIndexSuccSeed (index beta : G0) : G0 :=
  successor (veblen index beta)

private theorem indexSuccSeed_lt {index : G0} (data : LimitSequenceData index)
    (beta : G0) (n : Nat) :
    eval (veblenIndexSuccSeed index beta) <
      eval (veblenIndexSequence data (veblenIndexSuccSeed index beta) n) := by
  simp only [veblenIndexSuccSeed, eval_veblenIndexSequence, eval_successor, eval_veblen]
  have hi : eval (data.seq n) < eval index :=
    (lt_iff_eval_lt _ _).1 (data.lt n)
  have hfixed := Ordinal.veblen_veblen_of_lt hi (eval beta)
  have hlt : Ordinal.veblen (eval index) (eval beta) <
      Ordinal.veblen (eval (data.seq n))
        (Order.succ (Ordinal.veblen (eval index) (eval beta))) := by
    calc
      Ordinal.veblen (eval index) (eval beta) =
          Ordinal.veblen (eval (data.seq n))
            (Ordinal.veblen (eval index) (eval beta)) := hfixed.symm
      _ < _ := Ordinal.veblen_right_strictMono (eval (data.seq n)) (lt_succ _)
  have hlimit : IsSuccLimit (Ordinal.veblen (eval (data.seq n))
      (Order.succ (Ordinal.veblen (eval index) (eval beta)))) := by
    rcases eq_zero_or_pos (eval (data.seq n)) with hz | hp
    · rw [hz, Ordinal.veblen_zero_apply]
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
        (lt_of_le_of_lt zero_le (lt_succ _)).ne'
    · have hf := Ordinal.veblen_veblen_of_lt hp
          (Order.succ (Ordinal.veblen (eval index) (eval beta)))
      rw [Ordinal.veblen_zero_apply] at hf
      exact hf ▸ Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
        (Ordinal.veblen_pos.ne')
  exact hlimit.succ_lt hlt

/-- Certified next common fixed point at a limit Veblen index. -/
def LimitSequenceData.veblenIndexSucc {index arg beta : G0}
    (data : LimitSequenceData index) (ha : predecessor? arg = some beta) :
    LimitSequenceData (veblen index arg) :=
  indexSequenceData data (veblenIndexSuccSeed index beta)
    (indexSuccSeed_lt data beta)
    (by
      simp only [veblenIndexSuccSeed, eval_successor]
      apply (positive_index_limit data arg).succ_lt
      simp only [eval_veblen, predecessor?_sound ha]
      exact Ordinal.veblen_right_strictMono (eval index) (lt_succ _))
    (by
      simp only [veblenIndexSuccSeed, eval_successor, eval_veblen,
        predecessor?_sound ha, Ordinal.veblen_of_ne_zero (index_pos data).ne',
        Ordinal.derivFamily_succ])

@[simp]
theorem LimitSequenceData.veblenIndexZero_seq {index : G0}
    (data : LimitSequenceData index) (n : Nat) :
    (data.veblenIndexZero).seq n = veblen (data.seq n) zero := rfl

@[simp]
theorem LimitSequenceData.veblenIndexSucc_seq {index arg beta : G0}
    (data : LimitSequenceData index) (ha : predecessor? arg = some beta) (n : Nat) :
    (data.veblenIndexSucc ha).seq n =
      veblen (data.seq n) (successor (veblen index beta)) := rfl

theorem LimitSequenceData.veblenIndexZero_iSup_eval {index : G0}
    (data : LimitSequenceData index) :
    (⨆ n, eval (veblen (data.seq n) zero)) = eval (veblen index zero) := by
  simpa only [LimitSequenceData.veblenIndexZero_seq] using
    data.veblenIndexZero.iSup_eval

theorem LimitSequenceData.veblenIndexSucc_iSup_eval {index arg beta : G0}
    (data : LimitSequenceData index) (ha : predecessor? arg = some beta) :
    (⨆ n, eval (veblen (data.seq n) (successor (veblen index beta)))) =
      eval (veblen index arg) := by
  simpa only [LimitSequenceData.veblenIndexSucc_seq] using
    (data.veblenIndexSucc ha).iSup_eval

end G0
end OrdinalAnalysis
