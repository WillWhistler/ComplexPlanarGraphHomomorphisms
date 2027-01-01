module

public import SymPlGH.Bridge.PaletteActual.PaletteActualClosedLabelPacket
public import SymPlGH.Bridge.Palette.PaletteClosedFrameSemantics

/-!
# Official query from a source-paid actual closed gadget and label row

The physical gadget and its chosen palette labels are both in the
source word. The checked conversion prints a certified closed palette
code, and the recovery machine prints the official planar
bipartite Holant query. Its exact value includes the free-circle
factor; the factor cannot be silently omitted when the domain is zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured

/-- Complete standard-TM2 official query writer from the physical
closed gadget word and explicit matching palette-label bytes. -/
noncomputable def labelledActualClosedOfficialQueryProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (LabelledActualClosedSource P) (PlaneInput P)
      (labelledActualClosedSourceBitEncoding P signatureEncoding)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    (labelledActualClosedCodeProgram P signatureEncoding)

/-- The official query program recovers the closed palette input. -/
@[simp] theorem labelledActualClosedOfficialQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualClosedSource P) :
    (labelledActualClosedOfficialQueryProgram P
      signatureEncoding).run source =
      recoverClosedPaletteInput P
        (source.toClosedPaletteCode P) := rfl

/-- The official query has exactly the actual closed gadget value
after multiplying by one factor of `d` for every free circle. -/
theorem labelledActualClosedOfficialQueryProgram_value
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : LabelledActualClosedSource P) :
    source.val.1.val.evaluate Fin.elim0 =
      (d : P.K) ^ source.val.1.val.shape.circles *
        holant P.palette
          ((labelledActualClosedOfficialQueryProgram P
            signatureEncoding).run source).val := by
  let cert := Classical.choose source.property
  have hplanar : source.val.1.val.IsComponentwiseOuterPlane :=
    source.val.1.property.1
  have hvalue :=
    cert.closed_evaluate_eq_recoveredPlaneInput
      P source.val.1.val hplanar
  have hquery :
      recoverClosedPaletteInput P
          (source.toClosedPaletteCode P) =
        (cert.palette_plane_code hplanar).recoveredPlaneInput P
          cert.labelledCode source.val.1.val.boundaryCount_eq := by
    apply Subtype.ext
    rfl
  rw [labelledActualClosedOfficialQueryProgram_run, hquery]
  exact hvalue

end SymPlGH.Bridge
