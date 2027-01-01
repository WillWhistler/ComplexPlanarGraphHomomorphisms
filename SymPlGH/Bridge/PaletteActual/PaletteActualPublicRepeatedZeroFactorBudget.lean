module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveFactorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroPlacedMatrix

/-!
# Structural budget for a zero-width repeated-scope placed factor

The nullary branch uses the same fixed reciprocal placement as the
positive branch. Its narrow physical code has no terminal permutation
and fits the common two-width generator budget.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The zero-width public factor printer has the same two-width item
budget as a positive repeated factor, including any circles. -/
theorem FixedActualCSPRoutingResources.publicRepeatedZeroPlaced_itemCount_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    (((R.publicRepeatedZeroPlacedProgram P
      signatureEncoding).run input).val.2).itemCount ≤
      R.repeatedGeneratorBudget
        (input.val.val.val.2 + 1)
        input.val.val.val.1.scope.length := by
  let item := input.val.val.val.1
  let n := input.val.val.val.2
  obtain ⟨bounded, hboundedCode, hboundedCount⟩ :=
    R.exists_publicRepeatedZeroNarrowBudget P
      signatureEncoding input
  obtain ⟨narrow, hnarrowCode, hnarrowMatrix⟩ :=
    R.exists_publicRepeatedZeroNarrowMatrix P
      signatureEncoding input
  let count : ActualPaletteAnyWidthOperator P.palette → ℕ :=
    fun code => code.val.2.itemCount
  have hnarrowCount : narrow.val.itemCount ≤
      R.repeatedNarrowItemBudget item.scope.length := by
    have h0 := congrArg count hboundedCode
    have h1 := congrArg count hnarrowCode
    have heq := h1.symm.trans h0
    change narrow.val.itemCount = bounded.val.itemCount at heq
    exact heq.le.trans hboundedCount
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  let narrowTable :
      (Fin item.firstScope.length → Domain d) → P.K :=
    fun values => routed.physicalStepTable R input.val.seedTable
      (values ∘ Fin.cast input.property.symm)
  have hmatrix : narrow.val.operatorMatrix =
      Matrix.diagonal narrowTable := hnarrowMatrix
  have hplaced := publicFixedInversePlacementWriter_itemCount_le
    P.palette signatureEncoding R.crossing R.inverseCrossing
      item n input.val.val.property narrowTable narrow hmatrix
  have hcode :
      (R.publicRepeatedZeroPlacedProgram P
        signatureEncoding).run input =
      (publicFixedInversePlacementWriter P.palette
        signatureEncoding R.crossing R.inverseCrossing
        R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
          (input.val.val, narrow.asAnyWidth) := by
    change (publicFixedInversePlacementWriter P.palette
      signatureEncoding R.crossing R.inverseCrossing
      R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
        (input.val.val,
          (R.publicRepeatedZeroNarrowProgram P
            signatureEncoding).run input) = _
    rw [hnarrowCode]
  rw [hcode]
  change _ ≤ actualTableRouteItemBound (n + 1)
      R.crossing.val.itemCount +
      R.repeatedNarrowItemBudget item.scope.length +
      4 * (n + 1) +
      actualTableRouteItemBound (n + 1)
        R.inverseCrossing.val.itemCount
  calc
    _ ≤ actualTableRouteItemBound (n + 1)
          R.crossing.val.itemCount + narrow.val.itemCount +
        4 * (n + 1) +
        actualTableRouteItemBound (n + 1)
          R.inverseCrossing.val.itemCount := hplaced
    _ ≤ actualTableRouteItemBound (n + 1)
          R.crossing.val.itemCount +
        R.repeatedNarrowItemBudget item.scope.length +
        4 * (n + 1) +
        actualTableRouteItemBound (n + 1)
          R.inverseCrossing.val.itemCount := by omega

end SymPlGH.Bridge
