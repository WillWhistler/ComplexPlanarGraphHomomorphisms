module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositivePlacedMatrix

/-!
# Exact global diagonal of a public zero-width repeated constraint

The zero-width shrinking fold has no terminal permutation. Its actual
output is placed on the global cable with the same fixed inverse route
as the positive-width branch. The scalar records the shrinking and
placement corrections, including nullary constraints.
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

omit [Field F] in
private theorem castZeroPlacedSchedule_applyTable
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first)
    (table : (Fin source → Domain d) → F)
    (assignment : Fin first → Domain d) :
    (h ▸ schedule).applyTable table
        (assignment ∘ Fin.cast h.symm) =
      schedule.applyTable table assignment := by
  cases h
  rfl

/-- The two physical corrections of the zero-width branch are
explicit units. -/
noncomputable def PublicRepeatedZeroInput.factorScalar
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedZeroInput L) : F :=
  let item := input.val.val.val.1
  let globalN := input.val.val.val.2
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule (F := F) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  ((R.inverseCrossingScalar ^
    (adjacentWordOfTable globalN
      (publicScopeRoutePerm item (globalN + 1)
        input.val.val.property)).length : Fˣ) : F) *
    routed.physicalStepScalar R

/-- The factor scalar of a public zero-width repeated-scope input is nonzero. -/
theorem PublicRepeatedZeroInput.factorScalar_ne_zero
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedZeroInput L) :
    input.factorScalar R ≠ 0 := by
  unfold PublicRepeatedZeroInput.factorScalar
  exact mul_ne_zero (Units.ne_zero _)
    ((input.property ▸ publicCompiledIdentificationSchedule
      (F := F) (d := d) input.val.val.val.1).physicalStepScalar_ne_zero R)

/-- The zero-scope placed machine prints a genuine actual global
diagonal with the original CSP factor table. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroPlacedMatrix
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    ∃ placed : ActualPaletteFixedWidthOperator P.palette
        (input.val.val.val.2 + 1),
      (R.publicRepeatedZeroPlacedProgram P
        signatureEncoding).run input = placed.asAnyWidth ∧
      placed.val.operatorMatrix =
        (input.factorScalar R) •
          Matrix.diagonal input.val.factorTable := by
  let item := input.val.val.val.1
  let globalN := input.val.val.val.2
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
  obtain ⟨narrow, hnarrowCode, hnarrowMatrix⟩ :=
    R.exists_publicRepeatedZeroNarrowMatrix P
      signatureEncoding input
  have hnarrow : narrow.val.operatorMatrix =
      Matrix.diagonal narrowTable := hnarrowMatrix
  obtain ⟨placed, hplacedCode, hplacedMatrix⟩ :=
    publicFixedInversePlacementWriter_matrix P.palette
      signatureEncoding R.weight R.weight_nonzero
      R.crossing R.inverseCrossing R.crossing_matrix
      R.inverseCrossingScalar R.inverseCrossing_matrix
      R.crossing.val.itemCount R.inverseCrossing.val.itemCount
      le_rfl le_rfl item globalN input.val.val.property
      narrowTable narrow hnarrow
  refine ⟨placed, ?_, ?_⟩
  · change (publicFixedInversePlacementWriter P.palette
      signatureEncoding R.crossing R.inverseCrossing
      R.crossing.val.itemCount
      R.inverseCrossing.val.itemCount).run
        (input.val.val,
          (R.publicRepeatedZeroNarrowProgram P
            signatureEncoding).run input) = _
    rw [hnarrowCode]
    exact hplacedCode
  · rw [hplacedMatrix]
    ext row column
    by_cases heq : row = column
    · subst column
      simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_true, smul_eq_mul]
      have hcomp :
          (((row ∘ publicFirstVariable item
            (globalN + 1) input.val.val.property) ∘
              Fin.cast input.property.symm) ∘
                routed.terminalPermutation.symm) =
            ((row ∘ publicFirstVariable item
              (globalN + 1) input.val.val.property) ∘
                Fin.cast input.property.symm) := by
        funext index
        exact Fin.elim0 index
      have hidentified :
          routed.physicalStepTable R input.val.seedTable
              ((row ∘ publicFirstVariable item
                (globalN + 1) input.val.val.property) ∘
                  Fin.cast input.property.symm) =
            routed.physicalStepScalar R *
              input.val.factorTable row := by
        rw [routed.physicalStepTable_eq_applyTable_terminal R
          input.val.seedTable]
        change routed.physicalStepScalar R *
          routed.applyTable input.val.seedTable
            (((row ∘ publicFirstVariable item
              (globalN + 1) input.val.val.property) ∘
                Fin.cast input.property.symm) ∘
                  routed.terminalPermutation.symm) = _
        rw [hcomp]
        rw [castZeroPlacedSchedule_applyTable input.property schedule]
        exact congrArg (routed.physicalStepScalar R * ·)
          (input.val.schedule_globalValue row)
      dsimp only [narrowTable]
      rw [hidentified]
      dsimp only [PublicRepeatedZeroInput.factorScalar]
      ring
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_eq_right heq, smul_zero]

/-- The zero-scope matrix yields a chronological semantic letter
whose actual code is exactly the printed placed factor. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroLetter
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    ∃ letter : ActualDiagonalWordLetter P.palette
        (input.val.val.val.2 + 1),
      (R.publicRepeatedZeroPlacedProgram P
        signatureEncoding).run input =
          letter.gadget.asAnyWidth ∧
      letter.scalar = input.factorScalar R ∧
      letter.table = input.val.factorTable := by
  obtain ⟨placed, hcode, hmatrix⟩ :=
    R.exists_publicRepeatedZeroPlacedMatrix P
      signatureEncoding input
  let letter : ActualDiagonalWordLetter P.palette
      (input.val.val.val.2 + 1) :=
    { gadget := placed
      scalar := input.factorScalar R
      table := input.val.factorTable
      matrix_eq := hmatrix }
  exact ⟨letter, hcode, rfl, rfl⟩

end SymPlGH.Bridge
