module

public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.MixedEvaluationProblem

/-!
# Matching the exact-field presentations

The public GH field presentation supplies rational coordinates. These
coordinates determine the basis expected by PlanarHom's fixed-field
evaluator. The two evaluators then encode the same exact field value
on the one-label mixed instance. Their serialized output alphabets
remain distinct and require a physical word converter.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The rational basis of the field given by the coordinates of an exact field presentation. -/
noncomputable def ExactFieldPresentation.planarHomBasis
    (F : ExactFieldPresentation) :
    Module.Basis (Fin F.dimension) ℚ F.K :=
  Module.Basis.ofEquivFun F.coordinates

/-- The coordinates of the planar homomorphism basis are the presentation coordinates. -/
theorem ExactFieldPresentation.planarHomBasis_coordinates
    (F : ExactFieldPresentation) :
    F.planarHomBasis.equivFun = F.coordinates :=
  Module.Basis.equivFun_ofEquivFun F.coordinates

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

end SymPlGH.GHStatement
