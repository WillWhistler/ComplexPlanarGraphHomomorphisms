module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroOfficial

/-!
# Official query machine for a public zero-width repeated scope

The matching certificate for the public zero-width closed gadget and
label bytes is proof erased. The same costed graph-and-label printer
therefore produces a certified labelled source, followed by the
official fixed-palette query writer.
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

theorem FixedActualCSPRoutingResources.publicRepeatedZeroOutput_matches
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    let output := (R.publicRepeatedZeroOutputProgram P
      signatureEncoding).run input
    ∃ cert : PaletteFlagGadget P.palette output.1.val,
      output.2 = (closedActualLabelEncoding P output.1).encode
        cert.labels := by
  dsimp only
  obtain ⟨labelled, hval, _⟩ :=
    R.exists_publicRepeatedZeroOfficialValue P
      signatureEncoding input
  rw [← hval]
  exact labelled.property

/-- The public zero-width graph-and-label output is certified with
no additional runtime bits. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroLabelledProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (LabelledActualClosedSource P)
      (publicRepeatedZeroInputBitEncoding L)
      (labelledActualClosedSourceBitEncoding P
        signatureEncoding) :=
  (R.publicRepeatedZeroOutputProgram P
    signatureEncoding).certifyOutput
      (R.publicRepeatedZeroOutput_matches P signatureEncoding)

/-- The labelled program computes the labelled source of a zero repeated input. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroLabelledProgram_run_val
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    ((R.publicRepeatedZeroLabelledProgram P
      signatureEncoding).run input).val =
      (R.publicRepeatedZeroOutputProgram P
        signatureEncoding).run input := rfl

/-- The complete official fixed-palette query from one public
zero-width repeated-scope constraint. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedZeroOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedZeroInput L)
      (PlaneInput P)
      (publicRepeatedZeroInputBitEncoding L)
      (planeInputBitEncoding P) :=
  (labelledActualClosedOfficialQueryProgram P
    signatureEncoding).comp
      (R.publicRepeatedZeroLabelledProgram P
        signatureEncoding)

/-- The official query program recovers the closed input of the labelled source. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedZeroOfficialQueryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    (R.publicRepeatedZeroOfficialQueryProgram P
      signatureEncoding).run input =
      (labelledActualClosedOfficialQueryProgram P
        signatureEncoding).run
          ((R.publicRepeatedZeroLabelledProgram P
            signatureEncoding).run input) := rfl

end SymPlGH.Bridge
