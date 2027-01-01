module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedFullChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualClosedLabelPacket
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctLabelBytes

/-!
# Matching labelled closed source for a complete physical route

The actual closed gadget is printed by the auto-capped route and
trace program. A separate standard-TM2 prints the chosen vertex-label
bytes from the initial chosen row and route tables. Their equality to
one chosen standard palette certificate constructs a genuine labelled
closed source for the official query writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Costed byte stream for all shrinking steps and the positive-width
terminal permutation. -/
noncomputable def FixedActualCSPRoutingResources.routedFullLabelBytesProgram
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program
      ((List (List Bool) × List FinitePermutationTable) ×
        FinitePermutationTable)
      (List Bool)
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding bitstringEncoding)
          (listBitEncoding finitePermutationTableBitEncoding))
        finitePermutationTableBitEncoding)
      bitstringEncoding :=
  (encodedWordProgram (listBitEncoding bitstringEncoding)).comp
    R.routedFullLabelWordsProgram

/-- The full label bytes program encodes the routed full label words. -/
@[simp] theorem FixedActualCSPRoutingResources.routedFullLabelBytesProgram_run
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (source : (List (List Bool) × List FinitePermutationTable) ×
      FinitePermutationTable) :
    R.routedFullLabelBytesProgram.run source =
      (listBitEncoding bitstringEncoding).encode
        (R.routedFullLabelWordsProgram.run source) := rfl

/-- At width zero the terminal route is absent. -/
noncomputable def FixedActualCSPRoutingResources.routedZeroLabelBytesProgram
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program (List (List Bool) × List FinitePermutationTable)
      (List Bool)
      (prodBitEncoding (listBitEncoding bitstringEncoding)
        (listBitEncoding finitePermutationTableBitEncoding))
      bitstringEncoding :=
  (encodedWordProgram (listBitEncoding bitstringEncoding)).comp
    R.routedScheduleLabelWordsProgram

/-- The zero label bytes program encodes the routed schedule label words. -/
@[simp] theorem FixedActualCSPRoutingResources.routedZeroLabelBytesProgram_run
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (source : List (List Bool) × List FinitePermutationTable) :
    R.routedZeroLabelBytesProgram.run source =
      (listBitEncoding bitstringEncoding).encode
        (R.routedScheduleLabelWordsProgram.run source) := rfl

private theorem castClosedCert_labelWords
    {d : ℕ} {P : Presentation d}
    {first second : OrderedGadget P.K d 0}
    (h : first = second)
    (cert : PaletteFlagGadget P.palette second) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (h.symm ▸ cert).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  cases h
  rfl

private theorem closedLabelEncoding_encode_words
    {d : ℕ} (P : Presentation d)
    (gadget : ActualPaletteClosedGadget P.palette)
    (cert : PaletteFlagGadget P.palette gadget.val) :
    (closedActualLabelEncoding P gadget).encode cert.labels =
      (listBitEncoding bitstringEncoding).encode
        (LabelledCode.encodedWords closedVertexLabelEncoding
          cert.labelledCode) := rfl

private theorem transportedChosenTrace_labelWords
    {d : ℕ} (P : Presentation d)
    (width : ℕ)
    (chosen : ChosenActualFixedWidthOperator P.palette width)
    (closed : ActualPaletteClosedGadget P.palette)
    (hclosed : closed.val = chosen.actual.val.traceAll width) :
    LabelledCode.encodedWords closedVertexLabelEncoding
      (hclosed.symm ▸
        chosen.certificate.traceAll width chosen.standard).labelledCode =
      chosen.labelWords := by
  rw [castClosedCert_labelWords hclosed
    (chosen.certificate.traceAll width chosen.standard)]
  exact PaletteFlagGadget.traceAll_labelWords
    width chosen.certificate chosen.standard

private theorem exists_labelledClosed_of_chosenTrace
    {d : ℕ} (P : Presentation d)
    (width : ℕ)
    (chosen : ChosenActualFixedWidthOperator P.palette width)
    (closed : ActualPaletteClosedGadget P.palette)
    (labels : List Bool)
    (hclosed : closed.val = chosen.actual.val.traceAll width)
    (hlabels : labels =
      (listBitEncoding bitstringEncoding).encode chosen.labelWords) :
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val.1 = closed ∧ labelled.val.2 = labels := by
  let cert : PaletteFlagGadget P.palette closed.val :=
    hclosed.symm ▸
      chosen.certificate.traceAll width chosen.standard
  have hcertWords :=
    transportedChosenTrace_labelWords P width
      chosen closed hclosed
  have hbytes : labels =
      (closedActualLabelEncoding P closed).encode cert.labels := by
    rw [hlabels, closedLabelEncoding_encode_words]
    exact congrArg
      (listBitEncoding bitstringEncoding).encode
        hcertWords.symm
  exact ⟨⟨(closed, labels), ⟨cert, hbytes⟩⟩,
    rfl, rfl⟩

/-- The two costed positive-width outputs form a matching labelled
actual closed source. This is an existence theorem over a typed genuine
schedule; it does not add a branch selector or inspect equality of
abstract scalar tables to decide palette membership. -/
theorem FixedActualCSPRoutingResources.exists_routedFullLabelledSource
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {source : ℕ} (n : ℕ)
    (schedule : DiagonalIdentificationSchedule source (n + 1))
    (table : (Fin source → Domain d) → P.K)
    (initial : ChosenActualFixedWidthOperator P.palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    let terminal : FinitePermutationTable :=
      ⟨n, (schedule.terminalPermutation :
        Fin (n + 1) → Fin (n + 1))⟩
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val.1 =
        (actualRoutedAutoTerminalClosedProgram P
          signatureEncoding R).run
            (((initialBudget, initial.actual.asAnyWidth),
              schedule.stepRouteTables), terminal) ∧
      labelled.val.2 =
        R.routedFullLabelBytesProgram.run
          ((initial.labelWords, schedule.stepRouteTables),
            terminal) := by
  dsimp only
  let terminal : FinitePermutationTable :=
    ⟨n, (schedule.terminalPermutation :
      Fin (n + 1) → Fin (n + 1))⟩
  let closed := (actualRoutedAutoTerminalClosedProgram P
    signatureEncoding R).run
      (((initialBudget, initial.actual.asAnyWidth),
        schedule.stepRouteTables), terminal)
  let labels := R.routedFullLabelBytesProgram.run
    ((initial.labelWords, schedule.stepRouteTables), terminal)
  obtain ⟨final, hroute, hwords⟩ :=
    R.exists_chosenFullAutoRoute signatureEncoding n
      schedule table initial hdiagonal initialBudget hinitial
  have hclosed : closed.val =
      final.actual.val.traceAll (n + 1) := by
    change ((actualPaletteTraceAllProgram P.palette
      signatureEncoding).run
        ((R.routedAutoCappedTerminalProgram signatureEncoding).run
          (((initialBudget, initial.actual.asAnyWidth),
            schedule.stepRouteTables), terminal))).val = _
    rw [hroute, actualPaletteTraceAllProgram_run_val]
    rfl
  have hwords' :
      R.routedFullLabelWordsProgram.run
        ((initial.labelWords, schedule.stepRouteTables),
          terminal) = final.labelWords := by
    simpa only [terminal] using hwords
  have hlabels : labels =
      (listBitEncoding bitstringEncoding).encode
        final.labelWords := by
    have hbytes := R.routedFullLabelBytesProgram_run
      ((initial.labelWords, schedule.stepRouteTables),
        terminal)
    exact hbytes.trans
      (congrArg (listBitEncoding bitstringEncoding).encode
        hwords')
  exact exists_labelledClosed_of_chosenTrace P
    (n + 1) final closed labels hclosed hlabels

/-- At final width zero, the auto-capped shrinking fold and its
schedule label printer also form one matching labelled closed source.
No terminal route or terminal label block is inserted. -/
theorem FixedActualCSPRoutingResources.exists_routedZeroLabelledSource
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {source : ℕ}
    (schedule : DiagonalIdentificationSchedule source 0)
    (table : (Fin source → Domain d) → P.K)
    (initial : ChosenActualFixedWidthOperator P.palette source)
    (hdiagonal : initial.actual.val.operatorMatrix =
      Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.actual.val.itemCount ≤ initialBudget) :
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val.1 =
        (actualRoutedAutoZeroClosedProgram P
          signatureEncoding R).run
            ((initialBudget, initial.actual.asAnyWidth),
              schedule.stepRouteTables) ∧
      labelled.val.2 =
        R.routedZeroLabelBytesProgram.run
          (initial.labelWords, schedule.stepRouteTables) := by
  let closed := (actualRoutedAutoZeroClosedProgram P
    signatureEncoding R).run
      ((initialBudget, initial.actual.asAnyWidth),
        schedule.stepRouteTables)
  let labels := R.routedZeroLabelBytesProgram.run
    (initial.labelWords, schedule.stepRouteTables)
  obtain ⟨final, hfold, hwords⟩ :=
    R.exists_chosenAutoCappedScheduleFold
      signatureEncoding schedule table initial hdiagonal
        initialBudget hinitial
  have hclosed : closed.val =
      final.actual.val.traceAll 0 := by
    change ((actualPaletteTraceAllProgram P.palette
      signatureEncoding).run
        (((R.routedAutoCappedFoldProgram signatureEncoding).run
          ((initialBudget, initial.actual.asAnyWidth),
            schedule.stepRouteTables)).2)).val = _
    rw [hfold, actualPaletteTraceAllProgram_run_val]
    rfl
  have hlabels : labels =
      (listBitEncoding bitstringEncoding).encode
        final.labelWords := by
    have hbytes := R.routedZeroLabelBytesProgram_run
      (initial.labelWords, schedule.stepRouteTables)
    exact hbytes.trans
      (congrArg (listBitEncoding bitstringEncoding).encode
        hwords)
  exact exists_labelledClosed_of_chosenTrace P
    0 final closed labels hclosed hlabels

end SymPlGH.Bridge
