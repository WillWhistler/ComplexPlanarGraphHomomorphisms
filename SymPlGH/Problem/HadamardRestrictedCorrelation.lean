module

public import SymPlGH.Problem.WheelHadamardFixedVector
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Energy of a restricted Hadamard correlation

A fixed row restricted to a finite set has one unit of energy
per retained column. Multiplication by the conjugated Hadamard
table multiplies this energy by the order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A row supported at the fixed columns has its exact squared
correlation sum across all Hadamard rows. -/
theorem sum_normSq_restrictedHadamardRowCorrelation
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (T : Finset C) (a : C) :
    (∑ b, Complex.normSq (∑ j ∈ T, H a j * star (H b j))) =
      (Fintype.card C : ℝ) * T.card := by
  let U := Hᵀᴴ
  let v (j : C) := if j ∈ T then H a j else 0
  let conjugate := starRingEnd ℂ
  have mate : (U.map conjugate)ᵀ = Hᵀ := by
    ext i j
    simp only [U, conjugate, Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      starRingEnd_apply, star_star]
  have columnGram : (U.map conjugate)ᵀ * U = (Fintype.card C : ℂ) • 1 := by
    rw [mate]
    exact hadamard.transpose.mul_conjTranspose
  have retained : (Finset.univ.filter fun j => j ∈ T) = T := by
    ext j
    simp
  have read (b : C) : (U *ᵥ v) b = ∑ j ∈ T, H a j * star (H b j) := by
    simp only [U, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, ← Finset.sum_filter]
    simp only [retained, mul_comm]
  have each (j : C) : v j * conjugate (v j) = if j ∈ T then 1 else 0 := by
    by_cases kept : j ∈ T
    · simp only [v, kept, ite_true]
      exact Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
    · simp only [v, kept, ite_false, zero_mul]
  have source : (∑ j, v j * conjugate (v j)) = (T.card : ℂ) := by
    simp only [each, ← Finset.sum_filter, retained, Finset.sum_const, nsmul_one]
  have equal := SymPlGH.HadamardWheel.sum_mulVec_normSq_of_columnGram conjugate U
    (Fintype.card C : ℂ) columnGram v
  rw [source] at equal
  simp only [read, conjugate, Complex.mul_conj, ← Complex.ofReal_sum] at equal
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using equal

end SymPlGH.TwoSorted
