module

public import SymPlGH.Problem.DoubleDiamondAlgebraicKernel
public import SymPlGH.Core.ExactHermitianPowerSpectrum
public import SymPlGH.Core.AlgebraicHermitianEigenvalues
public import SymPlGH.Core.PositiveComponentRowEigenvectors
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The exact mode expansion of double diamond pinching

The eigenvalues of the normalized entry operator lie in the
closed real unit interval. Only their algebraic values and the
matrix powers are needed for the projector tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Statement
open scoped Classical Matrix BigOperators ComplexOrder

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The real shape of the modes gives algebraic spectral projectors
and the complete power expansion in the fixed entry numbering. -/
theorem exists_algebraicDoubleDiamondSpectrum (A : Matrix C C Qbar)
    (hadamard : (A.map qbarComplexEmbedding).IsHadamard) :
    ∃ (k : ℕ) (eigenvalue : Fin k → Qbar) (rho : Fin k → ℝ)
        (projector : Fin k → Matrix (C × C) (C × C) Qbar),
      (∀ i, qbarComplexEmbedding (eigenvalue i) = (rho i : ℂ)) ∧
      (∀ i, 0 ≤ rho i) ∧ (∀ i, rho i ≤ 1) ∧
      ∀ n : ℕ, algebraicDoubleDiamondPinching A ^ n = ∑ i, eigenvalue i ^ n • projector i := by
  let H := A.map qbarComplexEmbedding
  let T := algebraicDoubleDiamondPinching A
  have exactKernel : T.map qbarComplexEmbedding = (doubleDiamondPinching H).map Complex.ofRealHom :=
    algebraicDoubleDiamondPinching_map A
  have positive : (T.map qbarComplexEmbedding).PosSemidef :=
    exactKernel.symm ▸ doubleDiamondPinching_complexPosSemidef H
  let h := positive.isHermitian
  have stochastic := doubleDiamondPinching_doublyStochastic H hadamard
  have bound (i : C × C) : h.eigenvalues i ≤ 1 := by
    let v : C × C → ℂ := ⇑(h.eigenvectorBasis i)
    have live : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
    have eigen : (T.map qbarComplexEmbedding) *ᵥ v = (h.eigenvalues i : ℂ) • v :=
      h.mulVec_eigenvectorBasis i
    have eigenRead := (congrArg (fun M => M *ᵥ v) exactKernel).symm.trans eigen
    have hnorm := norm_eigenvalue_le_nonnegative_rowSum (doubleDiamondPinching H) 1
      (doubleDiamondPinching_nonnegative H) (sum_row_of_mem_doublyStochastic stochastic)
      (h.eigenvalues i : ℂ) v live eigenRead
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive.eigenvalues_nonneg i)] using hnorm
  choose lift liftRead using exists_lift_of_hermitian_eigenvalue T qbarComplexEmbedding
    (IsAlgClosed.splits T.charpoly) h
  obtain ⟨k,eigenvalue,projector,covered,powers,_⟩ :=
    exists_exactHermitianPowerSpectrum T qbarComplexEmbedding h lift liftRead
  choose repr repRead using covered
  exact ⟨k,eigenvalue,fun i => h.eigenvalues (repr i),projector,
    fun i => (congrArg qbarComplexEmbedding (repRead i)).trans (liftRead (repr i)),
    fun i => positive.eigenvalues_nonneg (repr i),fun i => bound (repr i),powers⟩

end SymPlGH.TwoSorted
