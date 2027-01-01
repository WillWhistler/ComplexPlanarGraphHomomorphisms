module

public import SymPlGH.Bridge.Challenge.ChallengePalettePlanarInsertion
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Swap the shores of a labelled bipartite code

The shape, ordered ports, and stored circles stay fixed. The machine
complements each side tag and retains the numeric signature index.
Swapping the two palette lists keeps the exact signature decoder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev PaletteLabelSideSwap.Code := LabelledCode (fun _ => Bool × ℕ)
open PaletteLabelSideSwap

/-- The palette with its two shores exchanged. -/
def swapPaletteSides {K : Type} {d : ℕ} (palette : Palette K d) : Palette K d :=
  ⟨palette.right, palette.left⟩

/-- Exchange the shore of a label. -/
def swapPaletteLabelSide (label : Bool × ℕ) : Bool × ℕ := (!label.1, label.2)

/-- The labelled code with the shores of all labels exchanged. -/
abbrev swapLabelledSides (code : Code) : Code :=
  ⟨code.shape, fun i => swapPaletteLabelSide (code.signatureCode i)⟩

/-- Swapping the sides keeps the shape. -/
@[simp] theorem swapLabelledSides_shape (code : Code) :
    (swapLabelledSides code).shape = code.shape := rfl

/-- Swapping the sides twice returns the code. -/
@[simp] theorem swapLabelledSides_swapLabelledSides (code : Code) :
    swapLabelledSides (swapLabelledSides code) = code := by
  cases code with
  | mk shape labels =>
      unfold swapLabelledSides
      congr
      funext i
      change swapPaletteLabelSide (swapPaletteLabelSide (labels i)) = labels i
      simp [swapPaletteLabelSide]

/-- The palette side of the opposite side after swapping is the original side. -/
@[simp] theorem paletteSide_swapPaletteSides {K : Type} {d : ℕ} (palette : Palette K d) (side : Bool) :
    paletteSide (swapPaletteSides palette) (!side) = paletteSide palette side := by
  cases side <;> rfl

/-- Swapping the palette sides and the side of the label gives the same closed palette signature. -/
theorem closedPaletteSignature_swapLabelledSides {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (arity : ℕ) (label : Bool × ℕ) :
    closedPaletteSignature (swapPaletteSides palette) arity (swapPaletteLabelSide label) =
      closedPaletteSignature palette arity label := by
  rcases label with ⟨side, label⟩
  cases side <;> rfl

/-- Swapping the labelled sides keeps the value of a code. -/
theorem swapLabelledSides_denote {K : Type} [Zero K] {d : ℕ}
    (palette : Palette K d) (code : Code) (well : code.shape.WellFormed) :
    (swapLabelledSides code).denote well (closedPaletteSignature (swapPaletteSides palette)) =
      code.denote well (closedPaletteSignature palette) := by
  unfold LabelledCode.denote
  congr 1
  funext vertex
  exact closedPaletteSignature_swapLabelledSides palette _ (code.signatureCode vertex)

/-- Swapping the labelled sides keeps a code plane. -/
theorem PalettePlaneCode.swapLabelledSides {K : Type} {d : ℕ}
    {palette : Palette K d} {code : Code} (plane : PalettePlaneCode palette code) :
    PalettePlaneCode (swapPaletteSides palette) (swapLabelledSides code) := by
  refine ⟨plane.wellFormed, plane.planar, ⟨?_, ?_⟩⟩
  · intro vertex
    have valid := plane.colorConsistent.1 vertex
    rcases tag : code.signatureCode vertex with ⟨side, label⟩
    change PaletteLabelValid (swapPaletteSides palette) (code.shape.arity vertex)
      (swapPaletteLabelSide (code.signatureCode vertex))
    rw [tag] at valid ⊢
    cases side <;> exact valid
  · intro first firstPort second secondPort joined
    have different := plane.colorConsistent.2 first firstPort second secondPort joined
    change (!(code.signatureCode first).1) ≠ (!(code.signatureCode second).1)
    exact fun equal => different (Bool.not_injective equal)

/-- Swapping the labelled sides moves the boundary to the other side. -/
theorem BoundaryMeetsSide.swapLabelledSides {code : Code} {side : Bool}
    (meets : BoundaryMeetsSide code side) :
    BoundaryMeetsSide (swapLabelledSides code) (!side) := by
  intro port
  obtain ⟨vertex, position, joined, colour⟩ := meets port
  exact ⟨vertex, position, joined, congrArg Bool.not colour⟩

abbrev SideLabelBits := prodBitEncoding boolBitEncoding natBitEncoding
abbrev FlatBits := LabelledCode.flatEncoding SideLabelBits

noncomputable def flatSwapLabelledSidesProgram :
    Program (ShapeCode × List (Bool × ℕ)) (ShapeCode × List (Bool × ℕ)) FlatBits FlatBits :=
  (mapFramedList ((ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).mapFirst natBitEncoding)).mapSecond
    ShapeCode.rawBackedBitEncoding

theorem swapLabelledSides_flat (code : Code) :
    flatSwapLabelledSidesProgram.run (LabelledCode.flat (Bool × ℕ) code) =
      LabelledCode.flat (Bool × ℕ) (swapLabelledSides code) := by
  change (code.shape, (List.ofFn code.signatureCode).map swapPaletteLabelSide) = _
  simp [LabelledCode.flat, swapLabelledSides, List.map_ofFn, Function.comp_def]

/-- A standard TM2 prints the conjugate side tags over the identical
complete raw shape. This works for open and closed codes. -/
noncomputable def swapLabelledSidesProgram :
    Program Code Code closedLabelledRawBackedBitEncoding closedLabelledRawBackedBitEncoding where
  run := swapLabelledSides
  outputSize := PolynomialOutputSize.transport_encoding
    (inputMap := LabelledCode.flat (Bool × ℕ)) (rawFunction := flatSwapLabelledSidesProgram.run)
    (function := swapLabelledSides)
    (LabelledCode.rawBacked_encode_eq_flat SideLabelBits)
    (fun code => by
      rw [swapLabelledSides_flat]
      exact LabelledCode.rawBacked_encode_eq_flat SideLabelBits (swapLabelledSides code))
    flatSwapLabelledSidesProgram.outputSize
  polytime := PolytimeComputable.transport_encoding
    (inputMap := LabelledCode.flat (Bool × ℕ)) (rawFunction := flatSwapLabelledSidesProgram.run)
    (function := swapLabelledSides)
    (LabelledCode.rawBacked_encode_eq_flat SideLabelBits)
    (fun code => by
      rw [swapLabelledSides_flat]
      exact LabelledCode.rawBacked_encode_eq_flat SideLabelBits (swapLabelledSides code))
    flatSwapLabelledSidesProgram.polytime

/-- `swapLabelledSidesProgram` computes `swapLabelledSides`. -/
@[simp] theorem swapLabelledSidesProgram_run (code : Code) :
    swapLabelledSidesProgram.run code = swapLabelledSides code := rfl

end SymPlGH.Bridge
