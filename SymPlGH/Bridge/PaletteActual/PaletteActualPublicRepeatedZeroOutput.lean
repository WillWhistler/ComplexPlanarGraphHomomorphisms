module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveQuery

/-!
# Public repeated scope at zero distinct-variable width

When the first-occurrence scope is empty, the physical identification
fold already has width zero. This branch closes the actual code and
prints its chosen labels without a terminal permutation table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Public constraints with no distinct scope variable. The certificate
has no runtime bytes. -/
abbrev PublicRepeatedZeroInput
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :=
  { input : PublicRepeatedScopeInput L //
    input.val.val.1.firstScope.length = 0 }

/-- The bit encoding of `PublicRepeatedZeroInput L`. -/
noncomputable def publicRepeatedZeroInputBitEncoding
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    BitEncoding (PublicRepeatedZeroInput L) :=
  BitEncoding.restrict (publicRepeatedScopeInputBitEncoding L) _

/-- Read the literal CSP item from the zero-width source. -/
noncomputable def publicRepeatedZeroRawConstraintProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedZeroInput L) RawConstraint
      (publicRepeatedZeroInputBitEncoding L)
      RawConstraint.bitEncoding :=
  (publicRepeatedRawConstraintProgram L).comp
    (Program.eraseSubtype
      (publicRepeatedScopeInputBitEncoding L) _)

/-- The raw constraint program returns the constraint of the input. -/
@[simp] theorem publicRepeatedZeroRawConstraintProgram_run
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (input : PublicRepeatedZeroInput L) :
    (publicRepeatedZeroRawConstraintProgram L).run input =
      input.val.val.val.1 := rfl

/-- The source-paid physical seed and shrinking route still use the
original repeated-scope compiler. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroSeedRouteProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      ((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
        List FinitePermutationTable)
      (publicRepeatedZeroInputBitEncoding L)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding P.palette
            signatureEncoding))
        (listBitEncoding finitePermutationTableBitEncoding)) :=
  (publicRepeatedSeedRouteProgram P.palette L
    signatureEncoding R.seed).comp
      (Program.eraseSubtype
        (publicRepeatedScopeInputBitEncoding L) _)

/-- The zero-width seed route program prints the seed and route of an empty first-occurrence scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroSeedRouteProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    (R.publicRepeatedZeroSeedRouteProgram P
      signatureEncoding).run input =
      (publicRepeatedSeedRouteProgram P.palette L
        signatureEncoding R.seed).run input.val := rfl

/-- Fixed chosen labels for the public seed. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroSeedLabelsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedZeroInput L)
      (List (List Bool))
      (publicRepeatedZeroInputBitEncoding L)
      (listBitEncoding bitstringEncoding) :=
  R.seed.seedLabelWordsProgram.comp
    (RawConstraint.labelProgram.comp
      (publicRepeatedZeroRawConstraintProgram L))

/-- The seed labels program writes the seed labels of a zero-width scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroSeedLabelsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedZeroInput L) :
    (R.publicRepeatedZeroSeedLabelsProgram P).run input =
      R.seed.seedLabelWordsProgram.run
        input.val.val.val.1.label := rfl

/-- Costed physical route tables, including any shrinking steps. -/
noncomputable def publicRepeatedZeroTablesProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedZeroInput L)
      (List FinitePermutationTable)
      (publicRepeatedZeroInputBitEncoding L)
      (listBitEncoding finitePermutationTableBitEncoding) :=
  (publicConstraintPermutationTablesProgram F d).comp
    (publicRepeatedZeroRawConstraintProgram L)

/-- The tables program computes the tables of a zero-width scope. -/
@[simp] theorem publicRepeatedZeroTablesProgram_run
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (input : PublicRepeatedZeroInput L) :
    (publicRepeatedZeroTablesProgram L).run input =
      (publicConstraintPermutationTablesProgram F d).run
        input.val.val.val.1 := rfl

/-- Close the actual auto-capped zero-width fold. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroClosedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (ActualPaletteClosedGadget P.palette)
      (publicRepeatedZeroInputBitEncoding L)
      (actualPaletteClosedGadgetBitEncoding P.palette
        signatureEncoding) :=
  (actualRoutedAutoZeroClosedProgram P
    signatureEncoding R).comp
      (R.publicRepeatedZeroSeedRouteProgram P
        signatureEncoding)

/-- The matching chosen label bytes omit the positive-width terminal
route block. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroLabelBytesProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedZeroInput L) (List Bool)
      (publicRepeatedZeroInputBitEncoding L)
      bitstringEncoding :=
  R.routedZeroLabelBytesProgram.comp
    ((R.publicRepeatedZeroSeedLabelsProgram P).fanout
      (publicRepeatedZeroTablesProgram L))

/-- The actual closed code and its labels come from one public CSP
source and fixed compiler resources. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroOutputProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (ActualPaletteClosedGadget P.palette × List Bool)
      (publicRepeatedZeroInputBitEncoding L)
      (prodBitEncoding
        (actualPaletteClosedGadgetBitEncoding P.palette
          signatureEncoding) bitstringEncoding) :=
  (R.publicRepeatedZeroClosedProgram P signatureEncoding).fanout
    (R.publicRepeatedZeroLabelBytesProgram P)

/-- The output program writes the output of a zero-width scope. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroOutputProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    (R.publicRepeatedZeroOutputProgram P
      signatureEncoding).run input =
      ((actualRoutedAutoZeroClosedProgram P
        signatureEncoding R).run
          ((R.publicRepeatedZeroSeedRouteProgram P
            signatureEncoding).run input),
        R.routedZeroLabelBytesProgram.run
          ((R.publicRepeatedZeroSeedLabelsProgram P).run input,
            (publicRepeatedZeroTablesProgram L).run input)) := rfl

end SymPlGH.Bridge
