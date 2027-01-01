module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedPlacementChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroOutput
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPlacedProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedAutoCappedChosenLabel

/-!
# Source-paid labels for the nullary repeated-scope narrow factor

At zero first-scope width the shrinking fold is already terminal.
Its physical output and chosen palette labels are both computed from
the literal public constraint and fixed routing resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private theorem castZeroChosen_actual
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).actual.asAnyWidth = entry.actual.asAnyWidth := by
  cases h
  rfl

private theorem castZeroChosen_labelWords
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).labelWords = entry.labelWords := by
  cases h
  rfl

private theorem castZeroSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

/-- Costed chosen-label row for the shrinking fold, with no terminal
route in the zero-width branch. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroNarrowLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedZeroInput L) (List (List Bool))
      (publicRepeatedZeroInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  R.routedScheduleLabelWordsProgram.comp
    ((R.publicRepeatedZeroSeedLabelsProgram P).fanout
      (publicRepeatedZeroTablesProgram L))

/-- The zero narrow label words program computes the routed schedule label words. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroNarrowLabelWordsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedZeroInput L) :
    (R.publicRepeatedZeroNarrowLabelWordsProgram P).run input =
      R.routedScheduleLabelWordsProgram.run
        ((R.seed.seedLabelWordsProgram).run
            input.val.val.val.1.label,
          (publicConstraintPermutationTablesProgram P.K d).run
            input.val.val.val.1) := rfl

/-- The exact zero-width physical narrow output carries the chosen
labels printed by the standard TM2 above. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroNarrowChosen
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    ∃ chosen : ChosenActualFixedWidthOperator P.palette
        input.val.val.val.1.firstScope.length,
      (R.publicRepeatedZeroNarrowProgram P
        signatureEncoding).run input = chosen.actual.asAnyWidth ∧
      (R.publicRepeatedZeroNarrowLabelWordsProgram P).run input =
        chosen.labelWords := by
  let item := input.val.val.val.1
  obtain ⟨seed, schedule, hseedRoute, hseedLabels, hdiagonal, _⟩ :=
    input.val.exists_chosenSeedRoute R.seed signatureEncoding
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  have htables : routed.stepRouteTables =
      schedule.stepRouteTables :=
    castZeroSchedule_tables input.property schedule
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables := by
    have h := congrArg Prod.snd hseedRoute
    simpa only [publicRepeatedSeedRouteProgram_run] using h
  have hsource :
      (R.publicRepeatedZeroSeedRouteProgram P
        signatureEncoding).run input =
        ((seed.actual.val.itemCount, seed.actual.asAnyWidth),
          routed.stepRouteTables) := by
    rw [R.publicRepeatedZeroSeedRouteProgram_run, hseedRoute]
    rw [htables]
  obtain ⟨final, hfold, hfoldLabels⟩ :=
    R.exists_chosenAutoCappedScheduleFold signatureEncoding
      routed input.val.seedTable seed hdiagonal
      seed.actual.val.itemCount le_rfl
  let chosen : ChosenActualFixedWidthOperator P.palette
      item.firstScope.length := input.property.symm ▸ final
  refine ⟨chosen, ?_, ?_⟩
  · change ((R.routedAutoCappedFoldProgram signatureEncoding).run
        ((R.publicRepeatedZeroSeedRouteProgram P
          signatureEncoding).run input)).2 = _
    rw [hsource, hfold]
    exact (castZeroChosen_actual input.property.symm final).symm
  · rw [R.publicRepeatedZeroNarrowLabelWordsProgram_run,
      hseedLabels, hroute, ← htables, hfoldLabels]
    exact (castZeroChosen_labelWords input.property.symm final).symm

end SymPlGH.Bridge
