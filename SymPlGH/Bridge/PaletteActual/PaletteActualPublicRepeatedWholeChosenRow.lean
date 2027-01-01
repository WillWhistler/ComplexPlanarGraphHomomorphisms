module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalPlacedChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalInstanceRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticWord
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Chosen whole-instance row for unrestricted repeated CSP scopes

Literal constraint order is retained in both the actual factor row
and the costed palette-label row. Width transport is proof-only.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private theorem castRepeatedRow_actual
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).actual.asAnyWidth = entry.actual.asAnyWidth := by
  cases h
  rfl

private theorem castRepeatedRow_labelWords
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).labelWords = entry.labelWords := by
  cases h
  rfl

/-- A standard TM2 prints the chronological label words for the
complete public CSP instance, including nullary constraints. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedWholeLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedInstanceInput L) (List (List Bool))
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  (flattenFramedList bitstringEncoding).comp
    ((mapFramedList (R.publicRepeatedTotalPlacedLabelWordsProgram P)).comp
      (publicRepeatedInstanceCanonicalInputsProgram L))

/-- The whole label words program concatenates the label words of the canonical inputs. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedWholeLabelWordsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedWholeLabelWordsProgram P).run source =
      ((publicRepeatedInstanceCanonicalInputs L source).map
        (R.publicRepeatedTotalPlacedLabelWordsProgram P).run).flatten := rfl

/-- Each source-paid factor and label block has one matching chosen
fixed-width operator, in literal constraint order. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedChosenRow
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ∃ entries : List (ChosenActualFixedWidthOperator P.palette
        source.val.variableCount),
      entries.map (fun entry => entry.actual.asAnyWidth) =
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source ∧
      (entries.map ChosenActualFixedWidthOperator.labelWords).flatten =
        (R.publicRepeatedWholeLabelWordsProgram P).run source := by
  let inputs := publicRepeatedInstanceCanonicalInputs L source
  have hwidth : ∀ input ∈ inputs,
      input.val.val.2 + 1 = source.val.variableCount := by
    intro input hinput
    exact publicRepeatedInstanceCanonicalInputs_width_of_mem
      source input hinput
  have hmain : ∀ (rows : List (PublicRepeatedScopeInput L)),
      (∀ input ∈ rows,
        input.val.val.2 + 1 = source.val.variableCount) →
      ∃ entries : List (ChosenActualFixedWidthOperator P.palette
          source.val.variableCount),
        entries.map (fun entry => entry.actual.asAnyWidth) =
          rows.map (R.publicRepeatedTotalPlacedProgram P
            signatureEncoding).run ∧
        (entries.map ChosenActualFixedWidthOperator.labelWords).flatten =
          (rows.map (R.publicRepeatedTotalPlacedLabelWordsProgram P).run).flatten := by
    intro rows hrows
    induction rows with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons input rest ih =>
        have hw : input.val.val.2 + 1 =
            source.val.variableCount := hrows input (by simp)
        have hrest : ∀ row ∈ rest,
            row.val.val.2 + 1 = source.val.variableCount := by
          intro row hrow
          exact hrows row (by simp [hrow])
        obtain ⟨entry, hrun, hlabels⟩ :=
          R.exists_publicRepeatedTotalPlacedChosen P
            signatureEncoding input
        let entry' : ChosenActualFixedWidthOperator P.palette
            source.val.variableCount := hw ▸ entry
        have hrun' :
            (R.publicRepeatedTotalPlacedProgram P
              signatureEncoding).run input =
            entry'.actual.asAnyWidth := by
          rw [hrun]
          exact (castRepeatedRow_actual hw entry).symm
        have hlabels' :
            (R.publicRepeatedTotalPlacedLabelWordsProgram P).run input =
            entry'.labelWords := by
          rw [hlabels]
          exact (castRepeatedRow_labelWords hw entry).symm
        obtain ⟨entries, hrunRest, hlabelsRest⟩ := ih hrest
        refine ⟨entry' :: entries, ?_, ?_⟩
        · simp only [List.map_cons]
          rw [hrun', hrunRest]
        · simp only [List.map_cons, List.flatten_cons]
          rw [← hlabels', hlabelsRest]
  obtain ⟨entries, hrun, hlabels⟩ := hmain inputs hwidth
  refine ⟨entries, ?_, ?_⟩
  · rw [R.publicRepeatedFactorRowProgram_run]
    unfold FixedActualCSPRoutingResources.publicRepeatedFactorRow
    calc
      _ = inputs.map (R.publicRepeatedTotalPlacedProgram P
            signatureEncoding).run := hrun
      _ = inputs.map (R.publicRepeatedPlacedCode P
            signatureEncoding) := by
        apply List.map_congr_left
        intro input _
        exact R.publicRepeatedTotalPlacedProgram_run P
          signatureEncoding input
  · rw [R.publicRepeatedWholeLabelWordsProgram_run]
    exact hlabels

end SymPlGH.Bridge
