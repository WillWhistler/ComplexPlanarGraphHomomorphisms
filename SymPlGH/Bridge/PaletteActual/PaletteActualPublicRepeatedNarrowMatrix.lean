module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPlacedProgram

/-!
# Exact public repeated-scope narrow matrix

The source-paid seed and route programs agree with one chosen seed and
one typed canonical schedule. The auto-capped fold and positive-width
terminal permutation therefore print an actual narrow diagonal whose
entries are the original identified table times explicit invertible
route scalars. At width zero the terminal factor is absent.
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

private theorem castNarrowActual_asAnyWidth
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette second) :
    (h.symm ▸ gadget).asAnyWidth = gadget.asAnyWidth := by
  cases h
  rfl

private theorem castNarrowActual_diagonal
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (gadget : ActualPaletteFixedWidthOperator palette second)
    (table : (Fin second → Domain d) → F)
    (hmatrix : gadget.val.operatorMatrix = Matrix.diagonal table) :
    (h.symm ▸ gadget).val.operatorMatrix =
      Matrix.diagonal (fun values : Fin first → Domain d =>
        table (values ∘ Fin.cast h.symm)) := by
  cases h
  exact hmatrix

private theorem castNarrowSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

private theorem castNarrowSchedule_terminal
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).terminalPermutation =
      (h ▸ schedule.terminalPermutation :
        Equiv.Perm (Fin second)) := by
  cases h
  rfl

/-- The positive public narrow-code program computes the complete
identified diagonal at the first-occurrence width. The existential
actual gadget has exactly the printed code. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositiveNarrowMatrix
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    let item := input.val.val.val.1
    let n := item.firstScope.length - 1
    let hwidth : item.firstScope.length = n + 1 :=
      (Nat.sub_add_cancel input.property).symm
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      publicCompiledIdentificationSchedule
        (F := P.K) (d := d) item
    let routed : DiagonalIdentificationSchedule
        item.scope.length (n + 1) := hwidth ▸ schedule
    let terminalScalar : P.Kˣ := R.inverseCrossingScalar ^
      (adjacentWordOfTable n routed.terminalPermutation).length
    ∃ narrow : ActualPaletteFixedWidthOperator P.palette
        item.firstScope.length,
      (R.publicRepeatedPositiveNarrowProgram P
        signatureEncoding).run input = narrow.asAnyWidth ∧
      narrow.val.operatorMatrix = Matrix.diagonal
        (fun values : Fin item.firstScope.length → Domain d =>
          (terminalScalar : P.K) *
            routed.physicalStepScalar R *
              routed.applyTable input.val.seedTable
                (values ∘ Fin.cast hwidth.symm)) := by
  dsimp only
  let item := input.val.val.val.1
  let n := item.firstScope.length - 1
  let hwidth : item.firstScope.length = n + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length (n + 1) := hwidth ▸ schedule
  let terminalScalar : P.Kˣ := R.inverseCrossingScalar ^
    (adjacentWordOfTable n routed.terminalPermutation).length
  obtain ⟨chosen, hcode, _, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedPositiveSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedPositiveSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
            chosen.actual.asAnyWidth), tables))
      (castNarrowSchedule_tables hwidth schedule).symm
  have hterminal :
      (publicRepeatedTerminalTableProgram L).run input =
        (⟨n, (routed.terminalPermutation :
          Fin (n + 1) → Fin (n + 1))⟩ :
          FinitePermutationTable) := by
    have h := input.terminalTable_eq_schedule
    dsimp only at h
    have hperm : routed.terminalPermutation =
        (hwidth ▸ schedule.terminalPermutation :
          Equiv.Perm (Fin (n + 1))) :=
      castNarrowSchedule_terminal hwidth schedule
    rw [hperm]
    exact h
  obtain ⟨final, hrun, hmatrix⟩ :=
    R.routedCappedTerminal_diagonal signatureEncoding
      n routed input.val.seedTable chosen.actual hdiagonal
      chosen.actual.val.itemCount le_rfl
  let narrow : ActualPaletteFixedWidthOperator P.palette
      item.firstScope.length := hwidth.symm ▸ final
  refine ⟨narrow, ?_, ?_⟩
  · change (R.routedAutoCappedTerminalProgram
      signatureEncoding).run
        ((R.publicRepeatedPositiveSeedRouteProgram P
          signatureEncoding).run input,
          (publicRepeatedTerminalTableProgram L).run input) = _
    rw [hsource, hterminal]
    rw [R.routedAutoCappedTerminalProgram_run,
      routed.stepRouteTables_length]
    rw [show chosen.actual.asAnyWidth.val.1 =
      item.scope.length from rfl]
    rw [hrun]
    exact (castNarrowActual_asAnyWidth hwidth final).symm
  · change narrow.val.operatorMatrix =
      Matrix.diagonal (fun values : Fin item.firstScope.length →
        Domain d =>
          (terminalScalar : P.K) *
            routed.physicalStepScalar R *
              routed.applyTable input.val.seedTable
                (values ∘ Fin.cast hwidth.symm))
    exact castNarrowActual_diagonal hwidth final
      (fun assignment => (terminalScalar : P.K) *
        routed.physicalStepScalar R *
          routed.applyTable input.val.seedTable assignment)
      hmatrix

/-- The zero-width public narrow-code program computes the physical
shrinking diagonal directly. It has no terminal route or its scalar. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroNarrowMatrix
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    let item := input.val.val.val.1
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      publicCompiledIdentificationSchedule
        (F := P.K) (d := d) item
    let routed : DiagonalIdentificationSchedule
        item.scope.length 0 := input.property ▸ schedule
    ∃ narrow : ActualPaletteFixedWidthOperator P.palette
        item.firstScope.length,
      (R.publicRepeatedZeroNarrowProgram P
        signatureEncoding).run input = narrow.asAnyWidth ∧
      narrow.val.operatorMatrix = Matrix.diagonal
        (fun values : Fin item.firstScope.length → Domain d =>
          routed.physicalStepTable R input.val.seedTable
            (values ∘ Fin.cast input.property.symm)) := by
  dsimp only
  let item := input.val.val.val.1
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    publicCompiledIdentificationSchedule
      (F := P.K) (d := d) item
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  obtain ⟨chosen, hcode, _, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedZeroSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedZeroSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
            chosen.actual.asAnyWidth), tables))
      (castNarrowSchedule_tables input.property schedule).symm
  obtain ⟨final, hrun, hmatrix⟩ :=
    R.routedAutoCappedScheduleFold_exact signatureEncoding
      routed input.val.seedTable chosen.actual hdiagonal
      chosen.actual.val.itemCount le_rfl
  let narrow : ActualPaletteFixedWidthOperator P.palette
      item.firstScope.length := input.property.symm ▸ final
  refine ⟨narrow, ?_, ?_⟩
  · change ((R.routedAutoCappedFoldProgram
      signatureEncoding).run
        ((R.publicRepeatedZeroSeedRouteProgram P
          signatureEncoding).run input)).2 = _
    rw [hsource, hrun]
    exact (castNarrowActual_asAnyWidth input.property final).symm
  · change narrow.val.operatorMatrix =
      Matrix.diagonal (fun values : Fin item.firstScope.length →
        Domain d =>
          routed.physicalStepTable R input.val.seedTable
            (values ∘ Fin.cast input.property.symm))
    exact castNarrowActual_diagonal input.property final
      (routed.physicalStepTable R input.val.seedTable)
      hmatrix

end SymPlGH.Bridge
