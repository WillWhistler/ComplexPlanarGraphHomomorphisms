module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicCoverFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarCoverRationalHardness

/-!
# The public cubic cover and singleton NAND hard seeds

Compose the checked signed-NAND cover interpolation with the Fig. 3
finite query, in the same rational answer codec. The paid
incidence printer then supplies the singleton NAND source with
equality arities three and four.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Reduction.Exact

/-- Every counting problem reduces by structured finite queries to the public cubic cover problem. -/
theorem caiFuXZZPublicCubicCover_finiteHard
    (problem : SymPlGH.Statement.CountingProblem) :
    Nonempty (StructuredFiniteQuery
      bitstringEncoding caiFuXZZCubicBipartitePlaneSourceBitEncoding
      natBitEncoding (valueBitEncoding caiFuGWNandSinglePresentation)
      problem.count caiFuXZZPublicVertexCoverValue) := by
  obtain ⟨source⟩ := xzzPublicPlaneCoverRational_encodedHard problem
  exact ⟨caiFuXZZPublicCoverCubicFiniteQuery.comp source⟩

end SymPlGH.Bridge
