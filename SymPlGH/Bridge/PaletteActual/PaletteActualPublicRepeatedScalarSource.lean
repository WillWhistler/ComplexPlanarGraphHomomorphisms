module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedCircleSource
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedScalarRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualWordOfficialRecovery

/-!
# Complete scalar and circle packet for repeated CSP recovery

The exact field scalar row is re-encoded in the fixed presentation
without changing its values. The paired official word and scalar row
are printed from the same public CSP source.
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

/-- The polynomial-time program sending `source` to `(R.publicRepeatedScalarRowProgram P).run
    source`. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedScalarCoordinatesProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedInstanceInput L) (List P.K)
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding P.bitEncoding) :=
  (mapFramedList
    (presentation_value_encoding_adapters P).toCoordinatesProgram).comp
      (R.publicRepeatedScalarRowProgram P)

/-- The scalar coordinates program lists the scalar row of the source. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedScalarCoordinatesProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedScalarCoordinatesProgram P).run source =
      (R.publicRepeatedScalarRowProgram P).run source := by
  change ((R.publicRepeatedScalarRowProgram P).run
    source).map id = _
  simp

/-- The program printing the scalar and circle packet of a repeated CSP instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedScalarLabelledWordProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L)
      (ScalarLabelledActualWordSource P signatureEncoding)
      (publicRepeatedInstanceInputBitEncoding L)
      (scalarLabelledActualWordSourceBitEncoding P signatureEncoding) :=
  (R.publicRepeatedCircleBoundedWordProgram P signatureEncoding).fanout
    (R.publicRepeatedScalarCoordinatesProgram P)

/-- The scalar labelled word program writes the labelled word with its scalars. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedScalarLabelledWordProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedScalarLabelledWordProgram P
      signatureEncoding).run source =
      ((R.publicRepeatedCircleBoundedWordProgram P
        signatureEncoding).run source,
        (R.publicRepeatedScalarRowProgram P).run source) := by
  rw [FixedActualCSPRoutingResources.publicRepeatedScalarLabelledWordProgram,
    Program.fanout_run,
    R.publicRepeatedScalarCoordinatesProgram_run]

end SymPlGH.Bridge
