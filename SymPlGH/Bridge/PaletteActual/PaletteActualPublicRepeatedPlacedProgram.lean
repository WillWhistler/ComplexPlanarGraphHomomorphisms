module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedFactorSemantic
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedInversePlacement

/-!
# Public repeated-scope factor placement

The source-paid shrinking fold first turns the fixed occurrence-width
seed into a diagonal on distinct scope variables. At positive width a
terminal physical permutation completes the identification; at width
zero the fold output is already terminal. The fixed-resource
placement writer then extends that narrow diagonal to the global cable.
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

/-- Erase well-formedness while retaining the literal public scope and
unary global-width tag. -/
noncomputable def publicRepeatedRouteInputProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedScopeInput L) PublicScopeRouteInput
      (publicRepeatedScopeInputBitEncoding L)
      publicScopeRouteInputBitEncoding :=
  Program.eraseSubtype publicScopeRouteInputBitEncoding _

/-- The program computing the route input of a positive repeated factor. -/
noncomputable def publicRepeatedPositiveRouteInputProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInput L) PublicScopeRouteInput
      (publicRepeatedPositiveInputBitEncoding L)
      publicScopeRouteInputBitEncoding :=
  (publicRepeatedRouteInputProgram L).comp
    (Program.eraseSubtype
      (publicRepeatedScopeInputBitEncoding L) _)

/-- The program computing the route input of a zero repeated factor. -/
noncomputable def publicRepeatedZeroRouteInputProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedZeroInput L) PublicScopeRouteInput
      (publicRepeatedZeroInputBitEncoding L)
      publicScopeRouteInputBitEncoding :=
  (publicRepeatedRouteInputProgram L).comp
    (Program.eraseSubtype
      (publicRepeatedScopeInputBitEncoding L) _)

/-- The full physical identification, before global placement. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveNarrowProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedPositiveInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) :=
  (R.routedAutoCappedTerminalProgram signatureEncoding).comp
    ((R.publicRepeatedPositiveSeedRouteProgram P
      signatureEncoding).fanout
      (publicRepeatedTerminalTableProgram L))

/-- The zero-width shrinking fold has no terminal permutation. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroNarrowProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedZeroInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) :=
  (projectSecond unaryNatBitEncoding
    (actualPaletteAnyWidthOperatorBitEncoding P.palette
      signatureEncoding)).comp
        ((R.routedAutoCappedFoldProgram signatureEncoding).comp
          (R.publicRepeatedZeroSeedRouteProgram P
            signatureEncoding))

/-- Full public repeated-scope factor at positive distinct width.
The physical output has the global cable width. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositivePlacedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedPositiveInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) :=
  (publicFixedInversePlacementWriter P.palette signatureEncoding
    R.crossing R.inverseCrossing
    R.crossing.val.itemCount R.inverseCrossing.val.itemCount).comp
      ((publicRepeatedPositiveRouteInputProgram L).fanout
        (R.publicRepeatedPositiveNarrowProgram P
          signatureEncoding))

/-- Full public repeated-scope factor when its first-scope width is
zero. Global placement still uses the source's unary cable width. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroPlacedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedZeroInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) :=
  (publicFixedInversePlacementWriter P.palette signatureEncoding
    R.crossing R.inverseCrossing
    R.crossing.val.itemCount R.inverseCrossing.val.itemCount).comp
      ((publicRepeatedZeroRouteInputProgram L).fanout
        (R.publicRepeatedZeroNarrowProgram P
          signatureEncoding))

end SymPlGH.Bridge
