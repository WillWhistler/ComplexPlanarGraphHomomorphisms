module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroNarrowChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedFullChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveOfficial

/-!
# Source-paid labels for a positive repeated-scope narrow factor

The chosen seed, shrinking schedule, and final permutation route
produce the exact physical narrow code. Their labels are printed by
a separate standard TM2 from the same public constraint.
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

private theorem castPositiveChosen_actual
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).actual.asAnyWidth = entry.actual.asAnyWidth := by
  cases h
  rfl

private theorem castPositiveChosen_labelWords
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).labelWords = entry.labelWords := by
  cases h
  rfl

private theorem castPositiveSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

private theorem castPositiveSchedule_terminal
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).terminalPermutation =
      (h ▸ schedule.terminalPermutation :
        Equiv.Perm (Fin second)) := by
  cases h
  rfl

/-- The source-paid label words include the shrinking fold and the
terminal same-width permutation. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveNarrowLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedPositiveInput L) (List (List Bool))
      (publicRepeatedPositiveInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  R.routedFullLabelWordsProgram.comp
    (((R.publicRepeatedPositiveSeedLabelsProgram P).fanout
      (publicRepeatedPositiveTablesProgram L)).fanout
        (publicRepeatedTerminalTableProgram L))

/-- The narrow label program writes the label words of a positive repeated scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveNarrowLabelWordsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedPositiveInput L) :
    (R.publicRepeatedPositiveNarrowLabelWordsProgram P).run input =
      R.routedFullLabelWordsProgram.run
        (((R.seed.seedLabelWordsProgram).run
            input.val.val.val.1.label,
          (publicConstraintPermutationTablesProgram P.K d).run
            input.val.val.val.1),
          (publicRepeatedTerminalTableProgram L).run input) := rfl

set_option maxHeartbeats 700000 in
/-- The costed positive narrow physical printer has a chosen
certificate whose labels are exactly the source-paid label word. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositiveNarrowChosen
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ∃ chosen : ChosenActualFixedWidthOperator P.palette
        input.val.val.val.1.firstScope.length,
      (R.publicRepeatedPositiveNarrowProgram P
        signatureEncoding).run input = chosen.actual.asAnyWidth ∧
      (R.publicRepeatedPositiveNarrowLabelWordsProgram P).run input =
        chosen.labelWords := by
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
  obtain ⟨seed, hseed, hseedLabels, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedPositiveSeedRouteProgram P
        signatureEncoding).run input =
          ((seed.actual.val.itemCount, seed.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedPositiveSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hseed, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((seed.actual.val.itemCount,
          seed.actual.asAnyWidth), tables))
      (castPositiveSchedule_tables hwidth schedule).symm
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
      castPositiveSchedule_terminal hwidth schedule
    rw [hperm]
    exact h
  obtain ⟨final, hfull, hfullLabels⟩ :=
    R.exists_chosenFullAutoRoute signatureEncoding n
      routed input.val.seedTable seed hdiagonal
      seed.actual.val.itemCount le_rfl
  let chosen : ChosenActualFixedWidthOperator P.palette
      item.firstScope.length := hwidth.symm ▸ final
  refine ⟨chosen, ?_, ?_⟩
  · change (R.routedAutoCappedTerminalProgram
        signatureEncoding).run
          ((R.publicRepeatedPositiveSeedRouteProgram P
            signatureEncoding).run input,
            (publicRepeatedTerminalTableProgram L).run input) = _
    rw [hsource, hterminal]
    exact hfull.trans
      (castPositiveChosen_actual hwidth.symm final).symm
  · rw [R.publicRepeatedPositiveNarrowLabelWordsProgram_run,
      hseedLabels, hroute, ← castPositiveSchedule_tables hwidth schedule,
      hterminal, hfullLabels]
    exact (castPositiveChosen_labelWords hwidth.symm final).symm

end SymPlGH.Bridge
