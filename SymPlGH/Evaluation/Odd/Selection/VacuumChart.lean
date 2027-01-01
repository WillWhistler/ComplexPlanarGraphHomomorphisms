module

public import SymPlGH.Evaluation.Odd.Selection.MatchingCut
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Core.SplitBlockUnitaryCoordinates

/-!
# The blocks of the vacuum (Lemma 15.17, first part)

Lemma 15.17: the vacuum `B = C_0` of the matching cut algebra is a
finite-dimensional star algebra of matrices, so it is a sum of matrix blocks `M_{d_a}`, each
acting on `S` with a multiplicity `m_a`.

* `MatchingCutAlgebra.VacuumChart`: a faithful star representation `ρ` of `⊕_a M_{d_a}` onto
  `B`, with `Tr ρ(X) = ∑_a m_a Tr X_a`.
* `MatchingCutAlgebra.exists_vacuumChart`, `MatchingCutAlgebra.vacuumChart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- Matrix block coordinates of the vacuum `B = C_0`: `ρ : ⊕_a M_{d_a} ≅ B`, star preserving,
with multiplicities `m_a` read off the trace. -/
structure VacuumChart where
  r : ℕ
  d : Fin r → ℕ
  d_pos : ∀ a, 0 < d a
  rho : SplitMatrixProduct d →ₐ[ℂ] Matrix A.ι A.ι ℂ
  injective : Function.Injective rho
  mem : ∀ X, rho X ∈ A.part 0
  surj : ∀ x ∈ A.part 0, ∃ X, rho X = x
  star : ∀ X, rho (fun a => (X a)ᴴ) = (rho X)ᴴ
  m : Fin r → ℕ
  m_pos : ∀ a, 0 < m a
  trace : ∀ X, (rho X).trace = ∑ a, (m a : ℂ) * (X a).trace

/-- Every vacuum has a chart of its blocks. -/
theorem exists_vacuumChart : Nonempty A.VacuumChart := by
  let B := A.vacuum
  let includeB : B →ₐ[ℂ] Matrix A.ι A.ι ℂ := B.toSubalgebra.val
  obtain ⟨k, d, nonzero, chart, stars⟩ :=
    adjointClosedMatrixRepresentation_compatibleSplit includeB Subtype.val_injective
      (fun X => ⟨star X, rfl⟩)
  let rho := includeB.comp chart.symm.toAlgHom
  have d_pos (a : Fin k) : 0 < d a := Nat.pos_of_ne_zero (nonzero a).out
  have starLaw (X : SplitMatrixProduct d) : rho (fun a => (X a)ᴴ) = (rho X)ᴴ := by
    let Y := chart.symm X
    have ar : chart (star Y) = fun a => (X a)ᴴ := by
      funext a
      rw [stars Y (star Y) rfl a]
      change (chart (chart.symm X) a)ᴴ = _
      rw [chart.apply_symm_apply]
    rw [← ar]
    change includeB (chart.symm (chart (star Y))) = (includeB Y)ᴴ
    rw [chart.symm_apply_apply]
    rfl
  have inj : Function.Injective rho := Subtype.val_injective.comp chart.symm.injective
  obtain ⟨m, W, m_pos, iso, _, split⟩ := exists_splitBlockUnitaryCoordinates d rho starLaw d_pos inj
  refine ⟨⟨k, d, d_pos, rho, inj, fun X => (chart.symm X).2, fun x hx => ⟨chart ⟨x, hx⟩, ?_⟩,
    starLaw, m, m_pos, fun X => ?_⟩⟩
  · change includeB (chart.symm (chart ⟨x, hx⟩)) = x
    rw [chart.symm_apply_apply]
    rfl
  · rw [split X, Matrix.trace_mul_cycle, iso, Matrix.one_mul, Matrix.trace_blockDiagonal']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, mul_comm]

/-- A chosen matrix block chart of the vacuum. -/
def vacuumChart : A.VacuumChart := Classical.choice A.exists_vacuumChart

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
