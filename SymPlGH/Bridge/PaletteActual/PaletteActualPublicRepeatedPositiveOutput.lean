module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTerminal
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedOfficialConstructed

/-!
# Public source to actual closed route and matching label bytes

For a positive first-occurrence width, the physical seed, its unary
item budget, all shrinking tables, and the terminal permutation are
computed from one valid public CSP constraint. Separate standard-TM2
programs close the actual gadget and print the palette-label bytes.
The semantic equation is supplied by the typed schedule comparison.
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

/-- Erase only the positive-width certificate before running the
source-paid seed and shrinking route compiler. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveSeedRouteProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      ((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
        List FinitePermutationTable)
      (publicRepeatedPositiveInputBitEncoding L)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding P.palette
            signatureEncoding))
        (listBitEncoding finitePermutationTableBitEncoding)) :=
  (publicRepeatedSeedRouteProgram P.palette L
    signatureEncoding R.seed).comp
      (Program.eraseSubtype
        (publicRepeatedScopeInputBitEncoding L) _)

/-- The positive seed route program prints the closed route and label bytes of a public
    repeated-scope input. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveSeedRouteProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    (R.publicRepeatedPositiveSeedRouteProgram P
      signatureEncoding).run input =
      (publicRepeatedSeedRouteProgram P.palette L
        signatureEncoding R.seed).run input.val := rfl

/-- Costed fixed-label lookup for the original CSP constraint. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveSeedLabelsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedPositiveInput L)
      (List (List Bool))
      (publicRepeatedPositiveInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  R.seed.seedLabelWordsProgram.comp
    (RawConstraint.labelProgram.comp
      (publicRepeatedPositiveRawConstraintProgram L))

/-- The seed labels program writes the seed labels of a positive repeated scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveSeedLabelsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedPositiveInput L) :
    (R.publicRepeatedPositiveSeedLabelsProgram P).run input =
      R.seed.seedLabelWordsProgram.run
        input.val.val.val.1.label := rfl

/-- Costed typed shrinking tables from the same public word. -/
noncomputable def publicRepeatedPositiveTablesProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInput L)
      (List FinitePermutationTable)
      (publicRepeatedPositiveInputBitEncoding L)
      (listBitEncoding finitePermutationTableBitEncoding) :=
  (publicConstraintPermutationTablesProgram F d).comp
    (publicRepeatedPositiveRawConstraintProgram L)

/-- The tables program computes the tables of a positive repeated scope. -/
@[simp] theorem publicRepeatedPositiveTablesProgram_run
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (input : PublicRepeatedPositiveInput L) :
    (publicRepeatedPositiveTablesProgram L).run input =
      (publicConstraintPermutationTablesProgram F d).run
        input.val.val.val.1 := rfl

/-- The complete source-paid positive-width physical route, followed
by actual closure. Its output remains a full actual gadget code. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveClosedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (ActualPaletteClosedGadget P.palette)
      (publicRepeatedPositiveInputBitEncoding L)
      (actualPaletteClosedGadgetBitEncoding P.palette
        signatureEncoding) :=
  (actualRoutedAutoTerminalClosedProgram P
    signatureEncoding R).comp
      ((R.publicRepeatedPositiveSeedRouteProgram P
        signatureEncoding).fanout
        (publicRepeatedTerminalTableProgram L))

/-- Independently print the matching chosen palette labels, in the
same order as the physical route and closure. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveLabelBytesProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedPositiveInput L) (List Bool)
      (publicRepeatedPositiveInputBitEncoding L)
      bitstringEncoding :=
  R.routedFullLabelBytesProgram.comp
    (((R.publicRepeatedPositiveSeedLabelsProgram P).fanout
      (publicRepeatedPositiveTablesProgram L)).fanout
        (publicRepeatedTerminalTableProgram L))

/-- Both physical outputs are computed from the same public source.
The graph and labels are not supplied by the caller. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveOutputProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (ActualPaletteClosedGadget P.palette × List Bool)
      (publicRepeatedPositiveInputBitEncoding L)
      (prodBitEncoding
        (actualPaletteClosedGadgetBitEncoding P.palette
          signatureEncoding) bitstringEncoding) :=
  (R.publicRepeatedPositiveClosedProgram P signatureEncoding).fanout
    (R.publicRepeatedPositiveLabelBytesProgram P)

/-- The output program writes the output of a positive repeated scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveOutputProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    (R.publicRepeatedPositiveOutputProgram P
      signatureEncoding).run input =
      ((actualRoutedAutoTerminalClosedProgram P
        signatureEncoding R).run
          (((R.publicRepeatedPositiveSeedRouteProgram P
            signatureEncoding).run input),
            (publicRepeatedTerminalTableProgram L).run input),
        R.routedFullLabelBytesProgram.run
          (((R.publicRepeatedPositiveSeedLabelsProgram P).run input,
            (publicRepeatedPositiveTablesProgram L).run input),
            (publicRepeatedTerminalTableProgram L).run input)) := rfl

end SymPlGH.Bridge
