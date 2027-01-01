module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveOfficial

/-!
# Official query machine for a public positive repeated scope

The public graph-and-label printer has a matching palette certificate
by the physical route theorem. The certificate is proof erased, so the
same standard TM2 emits a labelled closed source. Composing the
official query writer yields a polynomial-time query machine
whose only runtime input is the public constraint and unary width tag.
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

theorem FixedActualCSPRoutingResources.publicRepeatedPositiveOutput_matches
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    let output := (R.publicRepeatedPositiveOutputProgram P
      signatureEncoding).run input
    ∃ cert : PaletteFlagGadget P.palette output.1.val,
      output.2 = (closedActualLabelEncoding P output.1).encode
        cert.labels := by
  dsimp only
  obtain ⟨labelled, hval, _⟩ :=
    R.exists_publicRepeatedPositiveOfficialValue P
      signatureEncoding input
  rw [← hval]
  exact labelled.property

/-- The public closed gadget and its label bytes are certified by the
chosen seed and route. Certification prints no additional bits. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveLabelledProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (LabelledActualClosedSource P)
      (publicRepeatedPositiveInputBitEncoding L)
      (labelledActualClosedSourceBitEncoding P
        signatureEncoding) :=
  (R.publicRepeatedPositiveOutputProgram P
    signatureEncoding).certifyOutput
      (R.publicRepeatedPositiveOutput_matches P signatureEncoding)

/-- The labelled program computes the labelled source of a positive repeated input. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveLabelledProgram_run_val
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ((R.publicRepeatedPositiveLabelledProgram P
      signatureEncoding).run input).val =
      (R.publicRepeatedPositiveOutputProgram P
        signatureEncoding).run input := rfl

/-- One actual source-paid query for the positive-width public
repeated-scope constraint. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositiveOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedPositiveInput L)
      (PlaneInput P)
      (publicRepeatedPositiveInputBitEncoding L)
      (planeInputBitEncoding P) :=
  (labelledActualClosedOfficialQueryProgram P
    signatureEncoding).comp
      (R.publicRepeatedPositiveLabelledProgram P
        signatureEncoding)

/-- The official query program recovers the closed input of the labelled source. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositiveOfficialQueryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    (R.publicRepeatedPositiveOfficialQueryProgram P
      signatureEncoding).run input =
      (labelledActualClosedOfficialQueryProgram P
        signatureEncoding).run
          ((R.publicRepeatedPositiveLabelledProgram P
            signatureEncoding).run input) := rfl

end SymPlGH.Bridge
