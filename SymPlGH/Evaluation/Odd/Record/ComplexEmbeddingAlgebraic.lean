module

public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# The complex embedding of an exact field takes algebraic values

The field of an exact field presentation is finite dimensional over `ℚ` (through its coordinates), so every value of
its complex embedding is algebraic.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The complex embedding of an exact field takes algebraic values.** -/
theorem isAlgebraic_complexEmbedding_record (L : ExactFieldPresentation) (x : L.K) :
    IsAlgebraic ℚ (L.complexEmbedding x) := by
  have : FiniteDimensional ℚ L.K := LinearEquiv.finiteDimensional L.coordinates.symm
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom L.complexEmbedding.toRatAlgHom

end SymPlGH.Evaluation.Odd.Record
