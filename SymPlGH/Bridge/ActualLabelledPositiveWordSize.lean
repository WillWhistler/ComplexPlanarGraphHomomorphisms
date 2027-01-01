module

public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.CodeLabelledEncodingSize
public import SymPlGH.Bridge.ActualLabelledRawJuxtaposeMachine
public import SymPlGH.Bridge.Palette.PalettePositiveWordOutputSize
public import SymPlGH.Diagram.OrderedGadgetAnyWidthRectangularMachine
public import SymPlGH.Diagram.OrderedGadgetRectangularVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetBoundaryWidthMachine
public import SymPlGH.Diagram.OrderedGadgetSplitLabelOperations
public import SymPlGH.Core.PortOrder

/-!
# Source-paid size of chosen palette labels in actual positive words

Signature equality is irrelevant here: each vertex carries its chosen
shore and index. A fixed finite palette bounds the encoded size of
every such label, while the physical word constructor bounds its total
item count linearly in the word length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- Largest encoded chosen shore/index label in a fixed finite palette. -/
noncomputable def paletteChosenLabelBitBound
    (palette : Palette F d) : ℕ :=
  (Finset.univ : Finset (PaletteSignaturePosition palette)).sup
    (fun position =>
      (prodBitEncoding boolBitEncoding natBitEncoding).size
        (position.1, position.2.val))

/-- Every actual vertex label lies under the fixed palette bound,
even when multiple labels happen to decode to the same tensor. -/
theorem PaletteFlagGadget.chosenLabel_size_le
    {palette : Palette F d} {n : ℕ}
    {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget)
    (vertex : Fin gadget.shape.vertexCount) :
    (closedVertexLabelEncoding
      (gadget.shape.arity vertex)).size (cert.labels vertex) ≤
      paletteChosenLabelBitBound palette := by
  obtain ⟨index, hindex, _⟩ := cert.supported vertex
  let position : PaletteSignaturePosition palette :=
    ⟨(cert.labels vertex).1, index⟩
  have hsup := Finset.le_sup
    (s := (Finset.univ : Finset (PaletteSignaturePosition palette)))
    (f := fun position =>
      (prodBitEncoding boolBitEncoding natBitEncoding).size
        (position.1, position.2.val))
    (Finset.mem_univ position)
  simpa [paletteChosenLabelBitBound, position, hindex,
    closedVertexLabelEncoding] using hsup

/-- The complete raw-backed chosen-label code is polynomial in the
physical gadget's table-item count. This bound is used only for fixed
actual palette resources; variable encoded inputs are charged separately. -/
theorem PaletteFlagGadget.labelRaw_size_le_itemCount
    {palette : Palette F d} {n : ℕ}
    {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    closedLabelledRawBackedBitEncoding.size cert.labelledCode ≤
      2001 *
        (((2 * paletteChosenLabelBitBound palette + 5) *
          (1000 * (gadget.itemCount + 1) ^ 3 + 1) + 1) ^ 3) := by
  let L := paletteChosenLabelBitBound palette
  have hlabels : ∀ vertex : Fin gadget.shape.vertexCount,
      (closedVertexLabelEncoding (gadget.shape.arity vertex)).size
        (cert.labels vertex) ≤ L :=
    cert.chosenLabel_size_le
  have hdirect := LabelledCode.bitEncoding_size_le_linear_shape
    closedVertexLabelEncoding cert.labelledCode L hlabels
  have hraw := LabelledCode.rawBacked_size_le_direct_cubic
    closedVertexLabelEncoding cert.labelledCode
  have hshape := ShapeCode.bitEncoding_size_le_cubic gadget.shape
  have hshape' : ShapeCode.bitEncoding.size gadget.shape ≤
      1000 * (gadget.itemCount + 1) ^ 3 := by
    simpa [OrderedGadget.itemCount] using hshape
  calc
    closedLabelledRawBackedBitEncoding.size cert.labelledCode ≤
        2001 *
          ((LabelledCode.bitEncoding closedVertexLabelEncoding).size
            cert.labelledCode + 1) ^ 3 := hraw
    _ ≤ 2001 *
        (((2 * L + 5) *
          (ShapeCode.bitEncoding.size gadget.shape + 1) + 1) ^ 3) := by
      gcongr
      exact hdirect
    _ ≤ 2001 *
        (((2 * L + 5) *
          (1000 * (gadget.itemCount + 1) ^ 3 + 1) + 1) ^ 3) := by
      gcongr

/-- A degree-nine monomial form convenient for the threaded source
bound. Its coefficient depends only on the fixed palette. -/
theorem PaletteFlagGadget.labelRaw_size_le_itemCount_monomial
    {palette : Palette F d} {n : ℕ}
    {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    closedLabelledRawBackedBitEncoding.size cert.labelledCode ≤
      (2001 *
        (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)) *
        (gadget.itemCount + 1) ^ 9 := by
  let L := paletteChosenLabelBitBound palette
  let u := (gadget.itemCount + 1) ^ 3
  let M := (2 * L + 5) * 1001 + 1
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Nat.one_le_pow 3 _ (by omega)
  have hinner : 1000 * u + 1 ≤ 1001 * u := by omega
  have houter : (2 * L + 5) * (1000 * u + 1) + 1 ≤ M * u := by
    calc
      _ ≤ (2 * L + 5) * (1001 * u) + u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hinner) hu
      _ = M * u := by dsimp [M]; ring
  calc
    closedLabelledRawBackedBitEncoding.size cert.labelledCode ≤
        2001 * ((2 * L + 5) * (1000 * u + 1) + 1) ^ 3 :=
      cert.labelRaw_size_le_itemCount
    _ ≤ 2001 * (M * u) ^ 3 := by
      gcongr
    _ = (2001 * M ^ 3) * (gadget.itemCount + 1) ^ 9 := by
      dsimp [u]
      ring

end SymPlGH.Bridge
