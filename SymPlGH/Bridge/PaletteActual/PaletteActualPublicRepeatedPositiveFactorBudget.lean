module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroNarrowBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositivePlacedMatrix
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedPlacementItemBudget

/-!
# Structural budget for a positive repeated-scope placed factor

The narrow code budget and checked diagonal matrix are combined on
the same actual code. Fixed-resource global placement then gives a
bound in the public occurrence and global cable widths.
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

variable {F : Type} [Field F] {d : ℕ}

/-- One uniform structural budget for both branches after global
placement. Its two arguments are the public global and occurrence
widths, not bits supplied with the physical gadget. -/
noncomputable def FixedActualCSPRoutingResources.repeatedGeneratorBudget
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (globalWidth occurrenceWidth : ℕ) : ℕ :=
  actualTableRouteItemBound globalWidth R.crossing.val.itemCount +
    R.repeatedNarrowItemBudget occurrenceWidth +
    4 * globalWidth +
    actualTableRouteItemBound globalWidth
      R.inverseCrossing.val.itemCount

/-- The positive public factor printer has the stated exact
two-width item budget, including circles in the actual output. -/
theorem FixedActualCSPRoutingResources.publicRepeatedPositivePlaced_itemCount_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    (((R.publicRepeatedPositivePlacedProgram P
      signatureEncoding).run input).val.2).itemCount ≤
      R.repeatedGeneratorBudget
        (input.val.val.val.2 + 1)
        input.val.val.val.1.scope.length := by
  let item := input.val.val.val.1
  let n := input.val.val.val.2
  obtain ⟨bounded, hboundedCode, hboundedCount⟩ :=
    R.exists_publicRepeatedPositiveNarrowBudget P
      signatureEncoding input
  obtain ⟨narrow, hnarrowCode, hnarrowMatrix⟩ :=
    R.exists_publicRepeatedPositiveNarrowMatrix P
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
  let firstN := item.firstScope.length - 1
  let hwidth : item.firstScope.length = firstN + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length (firstN + 1) := hwidth ▸ schedule
  let terminalScalar : P.Kˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable firstN
      routed.terminalPermutation).length
  let narrowTable :
      (Fin item.firstScope.length → Domain d) → P.K :=
    fun values => (terminalScalar : P.K) *
      routed.physicalStepScalar R *
        routed.applyTable input.val.seedTable
          (values ∘ Fin.cast hwidth.symm)
  have hmatrix : narrow.val.operatorMatrix =
      Matrix.diagonal narrowTable := hnarrowMatrix
  have hplaced := publicFixedInversePlacementWriter_itemCount_le
    P.palette signatureEncoding R.crossing R.inverseCrossing
      item n input.val.val.property narrowTable narrow hmatrix
  have hcode :
      (R.publicRepeatedPositivePlacedProgram P
        signatureEncoding).run input =
      (publicFixedInversePlacementWriter P.palette
        signatureEncoding R.crossing R.inverseCrossing
        R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
          (input.val.val, narrow.asAnyWidth) := by
    change (publicFixedInversePlacementWriter P.palette
      signatureEncoding R.crossing R.inverseCrossing
      R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
        (input.val.val,
          (R.publicRepeatedPositiveNarrowProgram P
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
