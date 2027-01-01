module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandRecoveryProgram
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.SizeRelation

/-!
# Costed signed NAND to public planar cover queries

The ordered public queries are the exact `m+1` positive pendant-leaf samples
from an actual planar signed-NAND source with `m` literal unary rows. The
standard-TM2 answer program interpolates and applies the signed correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

noncomputable abbrev SourceBits_booleanCSPCaiFuXZZPlanarSignedNandFiniteQuery :=
  MixedCode.encoding.restrict (MixedCode.PlanarValid 1 1)

/-- The number of vertex covers of a public plane graph. -/
noncomputable def xzzPublicPlaneCoverNat (query : PlaneGraphInput) : ℕ :=
  Nat.card {cover : Finset
      (Fin (PlaneGraphInput.toLocalGraphCode query).val.variableCount) //
    GraphVertexCover
      (edgesOfCode (PlaneGraphInput.toLocalGraphCode query)) cover}

/-- The natural-number plane cover count cast to `ℚ` is the rational cover count. -/
theorem xzzPublicPlaneCoverNat_cast (query : PlaneGraphInput) :
    (xzzPublicPlaneCoverNat query : ℚ) =
      caiFuXZZGeneralPublicCoverValue query := rfl

/-- The natural value of a signed NAND source. -/
def xzzSignedNandNaturalValue
    (source : {g : MixedCode // g.PlanarValid 1 1}) : ℕ :=
  (xzzSignedMarkedValue
    (xzzSignedNandPlainInput source)
    (xzzSignedNandMarks source)).num.toNat

/-- The finite-query reduction from signed NAND sources to public planar cover counts. -/
noncomputable def xzzSignedNandToPublicCoverFiniteQuery :
    StructuredFiniteQuery SourceBits_booleanCSPCaiFuXZZPlanarSignedNandFiniteQuery.toFinEncoding
      publicInputBits.toFinEncoding natBitEncoding natBitEncoding
      xzzSignedNandNaturalValue xzzPublicPlaneCoverNat where
  queries := xzzSignedNandLeafTypedRow
  recover source answers :=
    xzzSignedNandCoverRecoveryProgram.run (source, answers)
  correct source := by
    have hrow : (xzzSignedNandLeafTypedRow source).map
        xzzPublicPlaneCoverNat = xzzSignedNandCoverAnswerRow source := rfl
    change xzzSignedNandCoverRecoveryProgram.run
      (source, (xzzSignedNandLeafTypedRow source).map
        xzzPublicPlaneCoverNat) = _
    rw [hrow]
    exact xzzSignedNandCoverRecoveryProgram_correct source
  queryProgram := xzzSignedNandLeafTypedRowProgram
  recoveryProgram := xzzSignedNandCoverRecoveryProgram
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The signed NAND reduction queries the typed leaf row. -/
@[simp] theorem xzzSignedNandToPublicCoverFiniteQuery_queries
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandToPublicCoverFiniteQuery.queries source =
      xzzSignedNandLeafTypedRow source := rfl

end SymPlGH.Bridge
