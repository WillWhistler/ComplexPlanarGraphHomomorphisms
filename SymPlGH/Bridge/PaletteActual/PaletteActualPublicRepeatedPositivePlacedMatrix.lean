module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedNarrowMatrix
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveInstanceRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWord

/-!
# Exact global diagonal of a public positive repeated constraint

The physical identification fold and terminal permutation give the
correct first-occurrence diagonal. The fixed inverse placement writer
then lifts it to the global cable. The remaining multiplicative factor
is the product of the explicit terminal, shrinking, and placement
scalars; the table itself is the original ordered-port CSP factor.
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

/-- The original public constraint factor at a full global
assignment, with the validated ordered arity cast. -/
noncomputable def PublicRepeatedScopeInput.factorTable
    {L : WeightedLanguage F d}
    (input : PublicRepeatedScopeInput L) :
    (Fin (input.val.val.2 + 1) → Domain d) → F :=
  fun assignment =>
    L.signature
      ⟨input.val.val.1.label, input.property.label_lt⟩
      (assignment ∘
        input.val.val.1.occurrenceVariable
          (input.val.val.2 + 1) input.val.property ∘
        Fin.cast input.property.scopeLength.symm)

omit [Field F] in
private theorem castPlacedSchedule_applyTable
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

/-- All three physical corrections are explicit and nonzero. -/
noncomputable def PublicRepeatedPositiveInput.factorScalar
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedPositiveInput L) : F :=
  let item := input.val.val.val.1
  let globalN := input.val.val.val.2
  let firstN := item.firstScope.length - 1
  let hwidth : item.firstScope.length = firstN + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule (F := F) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length (firstN + 1) := hwidth ▸ schedule
  ((R.inverseCrossingScalar ^
    (adjacentWordOfTable globalN
      (publicScopeRoutePerm item (globalN + 1)
        input.val.val.property)).length : Fˣ) : F) *
    ((R.inverseCrossingScalar ^
      (adjacentWordOfTable firstN
        routed.terminalPermutation).length : Fˣ) : F) *
      routed.physicalStepScalar R

/-- The factor scalar of a public positive repeated-scope input is nonzero. -/
theorem PublicRepeatedPositiveInput.factorScalar_ne_zero
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicRepeatedPositiveInput L) :
    input.factorScalar R ≠ 0 := by
  let item := input.val.val.val.1
  let firstN := item.firstScope.length - 1
  let hwidth : item.firstScope.length = firstN + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule (F := F) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length (firstN + 1) := hwidth ▸ schedule
  unfold PublicRepeatedPositiveInput.factorScalar
  exact mul_ne_zero
    (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (routed.physicalStepScalar_ne_zero R)

/-- The public positive-scope placement writer emits an actual global
diagonal with the literal CSP table and its full route scalar. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositivePlacedMatrix
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ∃ placed : ActualPaletteFixedWidthOperator P.palette
        (input.val.val.val.2 + 1),
      (R.publicRepeatedPositivePlacedProgram P
        signatureEncoding).run input = placed.asAnyWidth ∧
      placed.val.operatorMatrix =
        (input.factorScalar R) •
          Matrix.diagonal input.val.factorTable := by
  let item := input.val.val.val.1
  let globalN := input.val.val.val.2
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
  obtain ⟨narrow, hnarrowCode, hnarrowMatrix⟩ :=
    R.exists_publicRepeatedPositiveNarrowMatrix P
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
          (R.publicRepeatedPositiveNarrowProgram P
            signatureEncoding).run input) = _
    rw [hnarrowCode]
    exact hplacedCode
  · rw [hplacedMatrix]
    ext row column
    by_cases heq : row = column
    · subst column
      simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_true, smul_eq_mul]
      have hidentified :
          routed.applyTable input.val.seedTable
              ((row ∘ publicFirstVariable item
                (globalN + 1) input.val.val.property) ∘
                  Fin.cast hwidth.symm) =
            input.val.factorTable row := by
        rw [castPlacedSchedule_applyTable hwidth schedule]
        exact input.val.schedule_globalValue row
      dsimp only [narrowTable]
      rw [hidentified]
      dsimp only [PublicRepeatedPositiveInput.factorScalar,
        PublicRepeatedScopeInput.factorTable]
      ring
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        ite_eq_right heq, smul_zero]

/-- The placed matrix supplies exactly the semantic letter needed by
the chronological actual-word trace. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositiveLetter
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ∃ letter : ActualDiagonalWordLetter P.palette
        (input.val.val.val.2 + 1),
      (R.publicRepeatedPositivePlacedProgram P
        signatureEncoding).run input =
          letter.gadget.asAnyWidth ∧
      letter.scalar = input.factorScalar R ∧
      letter.table = input.val.factorTable := by
  obtain ⟨placed, hcode, hmatrix⟩ :=
    R.exists_publicRepeatedPositivePlacedMatrix P
      signatureEncoding input
  let letter : ActualDiagonalWordLetter P.palette
      (input.val.val.val.2 + 1) :=
    { gadget := placed
      scalar := input.factorScalar R
      table := input.val.factorTable
      matrix_eq := hmatrix }
  exact ⟨letter, hcode, rfl, rfl⟩

end SymPlGH.Bridge
