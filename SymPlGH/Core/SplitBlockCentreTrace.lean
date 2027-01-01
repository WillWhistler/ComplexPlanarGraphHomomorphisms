module

public import SymPlGH.Core.SplitBlockExpectationProjection
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The block-centre trace from the two partial traces

The two normalized partial traces occur in opposite tensor
orders. Composing them keeps one scalar on each diagonal block,
equal to that block's ordinary trace divided by its dimension.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {A : Type*} [Fintype A] [DecidableEq A] (d m : A → ℕ)

/-- Swap the two tensor factors within each block. -/
def swapSplitBlockFactors : SplitBlockCarrier d m ≃ SplitBlockCarrier m d :=
  Equiv.sigmaCongrRight fun a => Equiv.prodComm (Fin (d a)) (Fin (m a))

/-- The partial trace on the defining factor, in the original
numbered coordinates. -/
noncomputable def splitBlockCommutantExpectation
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ :=
  let swap := swapSplitBlockFactors d m
  (splitBlockExpectation m d (Y.submatrix swap.symm swap.symm)).submatrix swap swap

/-- The diagonal block trace, normalized by both dimensions. -/
noncomputable def splitBlockCentreExpectation
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ :=
  Matrix.blockDiagonal' fun a =>
    (((d a : ℂ) * (m a : ℂ))⁻¹ * (Y.blockDiag' a).trace) • 1

omit [Fintype A] in
/-- Within block `a`, the split block expectation of `Y` at `(i, u), (j, v)` is `(m a)⁻¹ * ∑ z, Y
    (a, i, z) (a, j, z)` when `u = v`, and zero otherwise. -/
theorem splitBlockExpectation_apply_on
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ)
    (a : A) (i j : Fin (d a)) (u v : Fin (m a)) :
    splitBlockExpectation d m Y ⟨a,i,u⟩ ⟨a,j,v⟩ =
      (m a : ℂ)⁻¹ * ((∑ z : Fin (m a), Y ⟨a,i,z⟩ ⟨a,j,z⟩) *
        (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ) u v) := by
  simp only [splitBlockExpectation, Matrix.blockDiagonal'_apply_eq,normalizedSecondPartialTrace,
    Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,Matrix.of_apply,Fintype.card_fin,
    Matrix.blockDiag'_apply]

omit [Fintype A] in
private theorem splitBlockCommutantExpectation_apply_on
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ)
    (a : A) (i j : Fin (d a)) (u v : Fin (m a)) :
    splitBlockCommutantExpectation d m Y ⟨a,i,u⟩ ⟨a,j,v⟩ =
      (d a : ℂ)⁻¹ * ((∑ z : Fin (d a), Y ⟨a,z,u⟩ ⟨a,z,v⟩) *
        (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) i j) := by
  change splitBlockExpectation m d (Y.submatrix (swapSplitBlockFactors d m).symm
    (swapSplitBlockFactors d m).symm) ⟨a,u,i⟩ ⟨a,v,j⟩ = _
  rw [splitBlockExpectation_apply_on]
  rfl

omit [Fintype A] in
/-- In the original block coordinates the product of the two
expectations is the expectation onto the centre. -/
theorem splitBlockExpectation_commutant_eq_centre
    (Y : Matrix (SplitBlockCarrier d m) (SplitBlockCarrier d m) ℂ) :
    splitBlockExpectation d m (splitBlockCommutantExpectation d m Y) =
      splitBlockCentreExpectation d m Y := by
  ext ⟨a,i,u⟩ ⟨b,j,v⟩
  by_cases same : a = b
  · subst b
    rw [splitBlockExpectation_apply_on,splitBlockCentreExpectation,Matrix.blockDiagonal'_apply_eq]
    simp_rw [splitBlockCommutantExpectation_apply_on]
    rw [Matrix.smul_apply,smul_eq_mul]
    by_cases first : i = j
    · subst j
      by_cases second : u = v
      · subst v
        simp only [Matrix.one_apply_eq,mul_one,Matrix.trace,Matrix.diag_apply,Matrix.blockDiag'_apply,
          Fintype.sum_prod_type,← Finset.mul_sum,mul_inv_rev,mul_assoc]
        rw [Finset.sum_comm]
      · have diff : (i,u) ≠ (i,v) := fun eq => second (congrArg Prod.snd eq)
        rw [Matrix.one_apply_ne second,Matrix.one_apply_ne diff,mul_zero,mul_zero,mul_zero]
    · have diff : (i,u) ≠ (j,v) := fun eq => first (congrArg Prod.fst eq)
      simp only [Matrix.one_apply_ne first,Matrix.one_apply_ne diff,mul_zero,Finset.sum_const_zero,zero_mul]
  · rw [splitBlockExpectation,splitBlockCentreExpectation,
      Matrix.blockDiagonal'_apply_ne _ _ _ same,Matrix.blockDiagonal'_apply_ne _ _ _ same]

end SymPlGH
