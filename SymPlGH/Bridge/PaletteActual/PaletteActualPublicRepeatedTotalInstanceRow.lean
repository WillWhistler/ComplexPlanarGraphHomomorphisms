module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalPlacedProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed whole-instance repeated-scope factor row

The total physical branch agrees with the proof-level positive/zero
selector. Framed-list mapping over the canonical public row therefore
prints the exact chronological actual factor word from only the raw
CSP instance, including nullary factors and repeated variable IDs.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The total standard TM2 prints precisely the checked branch's
actual placed code. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    (R.publicRepeatedTotalPlacedProgram P
      signatureEncoding).run input =
      R.publicRepeatedPlacedCode P signatureEncoding input := by
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · rw [R.publicRepeatedTotalPlacedProgram_run_zero
      P signatureEncoding input hzero]
    unfold FixedActualCSPRoutingResources.publicRepeatedPlacedCode
    rw [dite_eq_left hzero]
  · have hpositive : 0 < input.val.val.1.firstScope.length :=
      Nat.pos_of_ne_zero hzero
    rw [R.publicRepeatedTotalPlacedProgram_run_positive
      P signatureEncoding input hpositive]
    unfold FixedActualCSPRoutingResources.publicRepeatedPlacedCode
    rw [dite_eq_right hzero]

/-- A single source-paid standard TM2 emits the complete actual
factor row from the official raw CSP source bytes. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedFactorRowProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L)
      (List (ActualPaletteAnyWidthOperator P.palette))
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding P.palette
          signatureEncoding)) :=
  (mapFramedList
    (R.publicRepeatedTotalPlacedProgram P signatureEncoding)).comp
      (publicRepeatedInstanceCanonicalInputsProgram L)

/-- The machine's entire output is the proof-level ordered semantic
word, with no change to any physical code. -/
theorem FixedActualCSPRoutingResources.publicRepeatedFactorRowProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedFactorRowProgram P
      signatureEncoding).run source =
        R.publicRepeatedFactorRow P signatureEncoding source := by
  rw [FixedActualCSPRoutingResources.publicRepeatedFactorRowProgram,
    Program.comp_run, publicRepeatedInstanceCanonicalInputsProgram_run,
    mapFramedList_run]
  unfold FixedActualCSPRoutingResources.publicRepeatedFactorRow
  apply List.map_congr_left
  intro input _
  exact R.publicRepeatedTotalPlacedProgram_run P signatureEncoding input

end SymPlGH.Bridge
