module

public import SymPlGH.Core.GramComponentTopSpace
public import SymPlGH.Core.GramComponentWeightedProjector

/-!
# Projection onto component top vectors

Within a component the projection averages the dephased
coordinates and restores the gauge. Each diagonal entry is
the reciprocal of that component's cardinality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentPhaseChart

open scoped Classical Matrix

variable {X I : Type} [Fintype X] {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I)

/-- The points of a component. -/
def fibre (i : I) : Finset X :=
  Finset.univ.filter (fun x => C.component x = i)

/-- The orthogonal averaging matrix in the original gauge. -/
def componentTopProjection : Matrix X X ℂ :=
  fun x y => if C.component y = C.component x then
    C.phase x * star (C.phase y) / ((C.fibre (C.component x)).card : ℂ) else 0

private theorem energy_unit (i : I) :
    C.rowSumChart.energy i = ((C.fibre i).card : ℝ) := by
  have normSq (x : X) : ‖C.phase x‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,C.unitPhase]
  change (∑ x ∈ C.fibre i, ‖C.phase x‖ ^ 2) = _
  simp only [normSq, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The component top projection is the weighted top projection of the row-sum chart. -/
theorem componentTopProjection_eq_weighted :
    C.componentTopProjection = C.rowSumChart.weightedTopProjection := by
  ext x y
  change (if C.component y = C.component x then
    C.phase x * star (C.phase y) / ((C.fibre (C.component x)).card : ℂ) else 0) =
    if C.component y = C.component x then
      C.phase x * star (C.phase y) / (C.rowSumChart.energy (C.component x) : ℂ) else 0
  rw [C.energy_unit, Complex.ofReal_natCast]

/-- The top projection fixes vectors at the cap. -/
theorem componentTopProjection_eq_self_of_atCap
    (v : X → ℂ) (eigen : H.mulVec v = (C.cap : ℂ) • v) :
    C.componentTopProjection.mulVec v = v := by
  rw [C.componentTopProjection_eq_weighted]
  exact C.rowSumChart.weightedTopProjection_eq_self_of_atCap v eigen

/-- The range of the component top projection consists of eigenvectors at the cap. -/
theorem componentTopProjection_range_atCap (v : X → ℂ) :
    H.mulVec (C.componentTopProjection.mulVec v) = (C.cap : ℂ) • C.componentTopProjection.mulVec v := by
  rw [C.componentTopProjection_eq_weighted]
  exact C.rowSumChart.weightedTopProjection_range_atCap v

/-- The top projection is idempotent. -/
theorem componentTopProjection_idempotent :
    C.componentTopProjection * C.componentTopProjection = C.componentTopProjection := by
  rw [C.componentTopProjection_eq_weighted]
  exact C.rowSumChart.weightedTopProjection_idempotent

/-- The top projection is self-adjoint. -/
theorem componentTopProjection_adjoint :
    C.componentTopProjectionᴴ = C.componentTopProjection := by
  rw [C.componentTopProjection_eq_weighted]
  exact C.rowSumChart.weightedTopProjection_adjoint

end SymPlGH.Core.GramComponentPhaseChart
