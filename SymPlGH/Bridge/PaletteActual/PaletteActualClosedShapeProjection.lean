module

public import SymPlGH.Bridge.PaletteActual.PaletteActualTraceAllProgram
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid shape projection from a closed actual gadget

The actual gadget word stores a raw-backed shape frame followed by
dependent signature-table bytes. This machine extracts that shape
frame literally, without trying to recover palette side or label
metadata from the signature values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Extract the physical raw shape from a complete actual closed
operator code by projecting its first self-delimiting frame. -/
noncomputable def actualPaletteClosedShapeProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteClosedGadget palette) ShapeCode
      (actualPaletteClosedGadgetBitEncoding palette
        signatureEncoding)
      ShapeCode.rawBackedBitEncoding := by
  let S := ShapeCode.rawBackedBitEncoding
  let B := bitstringEncoding
  let raw := projectFirst S B
  let fields := fun input : ActualPaletteClosedGadget palette =>
    (input.val.shape,
      (finitePiBitEncoding (fun vertex :
          Fin input.val.shape.vertexCount =>
          signatureEncoding (input.val.shape.arity vertex))).encode
        input.val.signature)
  exact {
    run := fun input => input.val.shape
    outputSize := PolynomialOutputSize.transport_encoding
      fields (fun input => input.val.shape) (fun _ => rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      fields (fun input => input.val.shape) (fun _ => rfl)
      (by intro input; rfl) raw.polytime }

/-- The shape program returns the shape of the input. -/
@[simp] theorem actualPaletteClosedShapeProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPaletteClosedGadget palette) :
    (actualPaletteClosedShapeProgram palette
      signatureEncoding).run input = input.val.shape := rfl

end SymPlGH.Bridge
