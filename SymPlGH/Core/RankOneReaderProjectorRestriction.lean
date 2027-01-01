module

public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Ring.Torsion

/-!
# Rank of a restricted right action with rank-one readers

Orthogonal base projections resolve the base support. Tensoring
them with rank-one idempotents preserves the rank on every
compatible base projector. Trace computes this rank after
restriction, since the restricted operator is idempotent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {D H Y : Type*} [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

omit [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] [DecidableEq Y] in
/-- The outer product of a normalized column is an idempotent
of rank one. -/
theorem unitColumnOuterProduct_rankOne (v : Matrix Y Unit ℂ) (norm : vᴴ * v = 1) :
    (v * vᴴ) * (v * vᴴ) = v * vᴴ ∧ (v * vᴴ).rank = 1 := by
  let E : Matrix Y Y ℂ := v * vᴴ
  have idem : E * E = E := by
    change (v * vᴴ) * (v * vᴴ) = v * vᴴ
    calc
      _ = v * ((vᴴ * v) * vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [norm, Matrix.one_mul]
  change E * E = E ∧ E.rank = 1
  refine ⟨idem, ?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [← SymPlGH.Core.matrixIdempotent_trace_eq_rank _ idem]
  change (v * vᴴ).trace = _
  rw [Matrix.trace_mul_comm v vᴴ, norm]
  simp

end SymPlGH.CopyPartition
