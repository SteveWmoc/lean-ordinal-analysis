import OrdinalAnalysis.Gamma0.PrincipalMultiple
import OrdinalAnalysis.Gamma0.LimitSequence

/-!
# Fundamental sequences for canonical sums

Keep a leading principal block fixed while replacing its smaller limit tail
by a certified sequence. For a terminal principal block with coefficient
greater than one, retain one fewer copy of the principal and replace the
last copy by its sequence. No general ordinal addition algorithm is needed.
-/

namespace OrdinalAnalysis
namespace G0

open Ordinal

/-- Construct a descending canonical block. The stored coefficient is one
less than the mathematical coefficient. The proofs are erased at runtime. -/
def blockWithTail (index arg : G0) (coeff : Nat) (tail : G0)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg))
    (htail : eval tail < Ordinal.veblen (eval index) (eval arg)) : G0 :=
  ⟨.veblen index.1 arg.1 coeff tail.1,
    G0Term.isNormal_veblen_of_eval_bounds coeff index.2 arg.2 tail.2 harg htail⟩

@[simp]
theorem eval_blockWithTail (index arg : G0) (coeff : Nat) (tail : G0)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg))
    (htail : eval tail < Ordinal.veblen (eval index) (eval arg)) :
    eval (blockWithTail index arg coeff tail harg htail) =
      Ordinal.veblen (eval index) (eval arg) * (coeff.succ : Ordinal.{0}) +
        eval tail := rfl

/-- Transport a sequence certificate through addition of a fixed ordinal on
the left, provided that the new entries and target are computed by syntax. -/
private def liftAdd {a target : G0} (data : LimitSequenceData a)
    (f : Nat → G0)
    (h : ∃ base : Ordinal.{0},
      (∀ n, eval (f n) = base + eval (data.seq n)) ∧
      eval target = base + eval a) : LimitSequenceData target where
  seq := f
  isSuccLimit := by
    obtain ⟨base, _, htarget⟩ := h
    rw [htarget]
    exact Ordinal.isSuccLimit_add base data.isSuccLimit
  strictMono := by
    obtain ⟨_, hseq, _⟩ := h
    intro m n hmn
    apply (lt_iff_eval_lt _ _).2
    rw [hseq m, hseq n]
    exact (add_lt_add_iff_left _).2 ((lt_iff_eval_lt _ _).1 (data.strictMono hmn))
  lt n := by
    obtain ⟨_, hseq, htarget⟩ := h
    apply (lt_iff_eval_lt _ _).2
    rw [hseq n, htarget]
    exact (add_lt_add_iff_left _).2 ((lt_iff_eval_lt _ _).1 (data.lt n))
  cofinal := by
    obtain ⟨_, hseq, htarget⟩ := h
    intro α hα
    rw [htarget] at hα
    obtain ⟨β, hβ, hαβ⟩ :=
      (Ordinal.lt_add_iff_of_isSuccLimit data.isSuccLimit).1 hα
    obtain ⟨n, hn⟩ := data.cofinal β hβ
    refine ⟨n, ?_⟩
    rw [hseq n]
    exact hαβ.trans ((add_lt_add_iff_left _).2 hn)

/-- The terms of the sequence remain below the same leading principal. -/
theorem LimitSequenceData.seq_lt_principal {tail : G0}
    (data : LimitSequenceData tail) {index arg : G0}
    (htail : eval tail < Ordinal.veblen (eval index) (eval arg)) (n : Nat) :
    eval (data.seq n) < Ordinal.veblen (eval index) (eval arg) :=
  ((lt_iff_eval_lt _ _).1 (data.lt n)).trans htail

/-- Lift a certified smaller limit tail through an arbitrary leading block. -/
def LimitSequenceData.prependBlock {tail : G0} (data : LimitSequenceData tail)
    (index arg : G0) (coeff : Nat)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg))
    (htail : eval tail < Ordinal.veblen (eval index) (eval arg)) :
    LimitSequenceData (blockWithTail index arg coeff tail harg htail) :=
  liftAdd data
    (fun n => blockWithTail index arg coeff (data.seq n) harg
      (data.seq_lt_principal htail n))
    ⟨Ordinal.veblen (eval index) (eval arg) * (coeff.succ : Ordinal.{0}),
      fun n => eval_blockWithTail _ _ _ _ _ _,
      eval_blockWithTail _ _ _ _ _ _⟩

@[simp]
theorem LimitSequenceData.prependBlock_seq {tail : G0} (data : LimitSequenceData tail)
    (index arg : G0) (coeff : Nat)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg))
    (htail : eval tail < Ordinal.veblen (eval index) (eval arg)) (n : Nat) :
    (data.prependBlock index arg coeff harg htail).seq n =
      blockWithTail index arg coeff (data.seq n) harg
        (data.seq_lt_principal htail n) := rfl

/-- A sequence below the principal value also lies below the raw block's
leading principal, so it can be appended after one or more copies. -/
theorem LimitSequenceData.principalSeq_lt {index arg : G0}
    (data : LimitSequenceData (veblen index arg)) (n : Nat) :
    eval (data.seq n) < Ordinal.veblen (eval index) (eval arg) := by
  simpa only [eval_veblen] using (lt_iff_eval_lt _ _).1 (data.lt n)

/-- For a terminal principal block of coefficient k+2, keep k+1 copies
and approximate the final copy. Coefficient one uses the input certificate
itself. The argument condition is automatic for a canonical raw node. -/
def LimitSequenceData.veblenCoefficient {index arg : G0}
    (data : LimitSequenceData (veblen index arg)) (k : Nat)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg)) :
    LimitSequenceData (veblenMulNat index arg k.succ.succ) :=
  liftAdd data
    (fun n => blockWithTail index arg k (data.seq n) harg (data.principalSeq_lt n))
    ⟨Ordinal.veblen (eval index) (eval arg) * (k.succ : Ordinal.{0}),
      fun n => eval_blockWithTail _ _ _ _ _ _,
      by rw [eval_veblenMulNat, eval_veblen, Nat.cast_succ, mul_add_one]⟩

@[simp]
theorem LimitSequenceData.veblenCoefficient_seq {index arg : G0}
    (data : LimitSequenceData (veblen index arg)) (k : Nat)
    (harg : eval arg < Ordinal.veblen (eval index) (eval arg)) (n : Nat) :
    (data.veblenCoefficient k harg).seq n =
      blockWithTail index arg k (data.seq n) harg (data.principalSeq_lt n) := rfl

/-- A certified normal raw node is exactly the corresponding block constructor.
This exposes the constructor to a future structural classifier without
requiring any normalization of an already canonical node. -/
theorem blockWithTail_eq_node {i a t : G0Term} {k : Nat}
    (hn : G0Term.IsNormal (.veblen i a k t))
    (harg : eval (⟨a, hn.arg⟩ : G0) <
      Ordinal.veblen (eval (⟨i, hn.index⟩ : G0)) (eval (⟨a, hn.arg⟩ : G0)))
    (htail : eval (⟨t, hn.tail⟩ : G0) <
      Ordinal.veblen (eval (⟨i, hn.index⟩ : G0)) (eval (⟨a, hn.arg⟩ : G0))) :
    blockWithTail ⟨i, hn.index⟩ ⟨a, hn.arg⟩ k ⟨t, hn.tail⟩ harg htail =
      (⟨.veblen i a k t, hn⟩ : G0) := rfl

end G0
end OrdinalAnalysis
