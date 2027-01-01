module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyInitialForeignCount
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine

/-!
# Source-paired zero and positive Boolean copy dispatch

The encoded input contains the complete public incidence word and the
official temporary plane query supplied by the induced embedding.
Its erased certificate identifies that query with the induced target.
If the CSP has a variable, the host itself is a valid positive anchor
for the source-paid copy fold. With no variables, the temporary
palette has no foreign signature and the closed host is already a
fixed-palette code. The temporary plane query is a physical input
resource here; this is not a printer from a bare CSP representation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

private noncomputable abbrev Numbering := embedding.numbering
noncomputable abbrev BooleanCSPFixedCopySourceDispatch.Copies :=
  booleanDirectCopySignatures problem embedding.numbering
open BooleanCSPFixedCopySourceDispatch
private noncomputable abbrev Extended :=
  P.extend (Copies P problem embedding) []
private noncomputable abbrev PlaneBits :=
  planeInputBitEncoding (Extended P problem embedding)
private noncomputable abbrev HostBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem embedding) [])

/-- The induced temporary plane input is physically present beside
the incidence source. The exact-target equation is erased. -/
abbrev BooleanCSPPrintedInducedPair :=
  { input : BooleanCSPPrintedSourceTemporaryInput P problem
      embedding.numbering //
    input.val.2 = temporaryCopyPlaneInput P problem embedding right
      (embedding.numbering.markerSchedule problem)
      (embedding.temporaryCopyTargetMapMatches_induced P problem right) }

/-- The bit encoding of `BooleanCSPPrintedInducedPair P problem embedding right`. -/
noncomputable def booleanCSPPrintedInducedPairBitEncoding :
    BitEncoding (BooleanCSPPrintedInducedPair P problem
      embedding right) :=
  BitEncoding.restrict
    (booleanCSPPrintedSourceTemporaryInputBitEncoding P
      problem embedding.numbering)
    (fun input =>
      input.val.2 = temporaryCopyPlaneInput P problem embedding right
        (embedding.numbering.markerSchedule problem)
        (embedding.temporaryCopyTargetMapMatches_induced P problem right))

noncomputable def rawInducedClosedHostProgram :
    Program (BooleanCSPPrintedInducedPair P problem embedding right)
      (BooleanCSPPrintedSourceClosedHost P problem
        embedding.numbering)
      (booleanCSPPrintedInducedPairBitEncoding P problem
        embedding right)
      (booleanCSPPrintedSourceClosedHostBitEncoding P problem
        embedding.numbering) := by
  let function := fun input :
      BooleanCSPPrintedInducedPair P problem embedding right =>
    (booleanCSPPrintedSourceCanonicalHostProgram P problem
      embedding.numbering).run input.val
  let raw := booleanCSPPrintedSourceCanonicalHostProgram P problem
    embedding.numbering
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- With a source variable, the physically supplied induced host is
positive and can itself serve as the fold anchor. -/
noncomputable def BooleanCSPPrintedInducedPair.toPositive
    (hvariable : Nonempty problem.Variable)
    (input : BooleanCSPPrintedInducedPair P problem embedding right) :
    BooleanCSPPrintedSourcePositiveHost P problem
      embedding.numbering := by
  let host := (rawInducedClosedHostProgram P problem embedding right).run input
  have hpositive : 0 < foreignVertexCount P.palette host.val.2.code := by
    have hinput := input.property
    have hsource := host.property
    change input.val.val.2 = _ at hinput
    change host.val.1 = embedding.numbering.rawCode problem at hsource
    have hhost : host.val.2 =
      temporaryCopyClosedHost P problem embedding right
        (embedding.numbering.markerSchedule problem)
        (embedding.temporaryCopyTargetMapMatches_induced P
          problem right) := by
      change canonicalExtendedHost P (Copies P problem embedding) []
        input.val.val.2 = _
      rw [hinput]
      rfl
    rw [hhost]
    exact embedding.temporaryHost_foreignCount_pos P problem right
      (Classical.choice hvariable)
  exact ⟨(host.val.1, ⟨host.val.2, hpositive⟩), host.property⟩

end SymPlGH.Bridge
