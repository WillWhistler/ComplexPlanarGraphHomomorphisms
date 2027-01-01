module

public import SymPlGH.Bridge.PaletteActual.PaletteActualClosedShapeProjection
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine
public import SymPlGH.Bridge.Palette.PaletteFlagGadget

/-!
# Source-paid palette labels for an actual closed gadget

A complete actual gadget word contains its shape and full signature
tables, but not which palette side and index were used at each vertex.
The source here adds exactly those chosen label bytes, with a proof
that they form a valid fixed-palette certificate for the gadget.
The writer projects the actual shape and reuses the supplied labels
to print a genuine certified closed palette code. It does not infer
palette labels from equal signature values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bit encoding of `Fin gadget.val.shape.vertexCount → Bool × ℕ`. -/
def closedActualLabelEncoding
    {d : ℕ} (P : Presentation d)
    (gadget : ActualPaletteClosedGadget P.palette) :
    BitEncoding (Fin gadget.val.shape.vertexCount → Bool × ℕ) :=
  finitePiBitEncoding (fun vertex =>
    closedVertexLabelEncoding (gadget.val.shape.arity vertex))

/-- The extra public bits are only a framed encoded vertex-label row.
Existence of its matching flag certificate is erased. -/
abbrev LabelledActualClosedSource
    {d : ℕ} (P : Presentation d) :=
  { packet : ActualPaletteClosedGadget P.palette × List Bool //
    ∃ cert : PaletteFlagGadget P.palette packet.1.val,
      packet.2 = (closedActualLabelEncoding P packet.1).encode
        cert.labels }

/-- The bit encoding of `LabelledActualClosedSource P`. -/
noncomputable def labelledActualClosedSourceBitEncoding
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    BitEncoding (LabelledActualClosedSource P) :=
  BitEncoding.restrict
    (prodBitEncoding
      (actualPaletteClosedGadgetBitEncoding P.palette
        signatureEncoding) bitstringEncoding) _

/-- The selected physical label witness builds the exact certified
closed palette code on the actual gadget's shape. -/
noncomputable def LabelledActualClosedSource.toClosedPaletteCode
    {d : ℕ} (P : Presentation d)
    (source : LabelledActualClosedSource P) :
    ClosedPaletteCode P := by
  let cert := Classical.choose source.property
  let gadget := source.val.1.val
  have hplanar : gadget.IsComponentwiseOuterPlane :=
    source.val.1.property.1
  exact ⟨cert.labelledCode, cert.palette_plane_code hplanar,
    gadget.boundaryCount_eq⟩

theorem labelledActualClosed_raw_encode
    {d : ℕ} (P : Presentation d)
    (source : LabelledActualClosedSource P) :
    (closedPaletteCodeRawBackedBitEncoding P).encode
        (source.toClosedPaletteCode P) =
      (prodBitEncoding ShapeCode.rawBackedBitEncoding
        bitstringEncoding).encode
          (source.val.1.val.shape, source.val.2) := by
  let cert := Classical.choose source.property
  have hlabels : source.val.2 =
      (closedActualLabelEncoding P source.val.1).encode
        cert.labels :=
    Classical.choose_spec source.property
  rw [hlabels]
  rfl

/-- The physical machine keeps the signature-bearing actual code as
input, projects only its raw shape, and combines it with the supplied
palette-label bytes. The output is a certified closed palette code. -/
noncomputable def labelledActualClosedCodeProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (LabelledActualClosedSource P) (ClosedPaletteCode P)
      (labelledActualClosedSourceBitEncoding P signatureEncoding)
      (closedPaletteCodeRawBackedBitEncoding P) := by
  let A := actualPaletteClosedGadgetBitEncoding P.palette
    signatureEncoding
  let B := bitstringEncoding
  let input := prodBitEncoding A B
  let shape := (actualPaletteClosedShapeProgram P.palette
    signatureEncoding).comp (projectFirst A B)
  let labels := projectSecond A B
  let raw := shape.fanout labels
  exact {
    run := LabelledActualClosedSource.toClosedPaletteCode P
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val (LabelledActualClosedSource.toClosedPaletteCode P)
      (fun _ => rfl)
      (fun source => (labelledActualClosed_raw_encode P source).symm)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val (LabelledActualClosedSource.toClosedPaletteCode P)
      (fun _ => rfl)
      (fun source => (labelledActualClosed_raw_encode P source).symm)
      raw.polytime }

/-- The code program computes the closed palette code of a source. -/
@[simp] theorem labelledActualClosedCodeProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualClosedSource P) :
    (labelledActualClosedCodeProgram P signatureEncoding).run
      source = source.toClosedPaletteCode P := rfl

end SymPlGH.Bridge
