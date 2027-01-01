module

public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding

/-!
# Encoded size from structural size and bounded labels

The raw-backed complete gadget encoding has polynomial length in its
structural item count whenever each vertex label has bounded encoded
length. The label bound is a resource hypothesis; it holds for a fixed
finite palette after the palette labels are identified.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH

variable {R : Type} {d n : ℕ}

/-- Uniform label size and structural item count give an explicit bound
for the complete raw-backed gadget word. -/
theorem rawBacked_size_le_of_bounded_labels
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d n) (labelBound : ℕ)
    (hlabels : ∀ vertex : Fin gadget.shape.vertexCount,
      (signatureEncoding (gadget.shape.arity vertex)).size
        (gadget.signature vertex) ≤ labelBound) :
    (rawBackedBitEncoding signatureEncoding).size gadget ≤
      2001 *
        ((2 * labelBound + 5) *
          (1000 * (gadget.itemCount + 1) ^ 3 + 1) + 1) ^ 3 := by
  let code := gadget.toLabelledCode
  have hlabelCode : ∀ vertex : Fin code.shape.vertexCount,
      (signatureEncoding (code.shape.arity vertex)).size
        (code.signatureCode vertex) ≤ labelBound := by
    exact hlabels
  have hlinear := LabelledCode.bitEncoding_size_le_linear_shape
    signatureEncoding code labelBound hlabelCode
  have hshape := ShapeCode.bitEncoding_size_le_cubic gadget.shape
  change (LabelledCode.rawBackedBitEncoding signatureEncoding).size code ≤ _
  calc
    _ ≤ 2001 *
        ((LabelledCode.bitEncoding signatureEncoding).size code + 1) ^ 3 :=
      LabelledCode.rawBacked_size_le_direct_cubic signatureEncoding code
    _ ≤ 2001 *
        ((2 * labelBound + 5) *
          (ShapeCode.bitEncoding.size gadget.shape + 1) + 1) ^ 3 := by
      gcongr
      simpa only [code, toLabelledCode] using hlinear
    _ ≤ 2001 *
        ((2 * labelBound + 5) *
          (1000 * (gadget.itemCount + 1) ^ 3 + 1) + 1) ^ 3 := by
      gcongr
      simpa only [itemCount] using hshape

/-- A monomial form of the complete-word bound, suitable for a
threaded-list state envelope. The constant depends only on the
fixed label budget. -/
theorem rawBacked_size_le_monomial_of_bounded_labels
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : OrderedGadget R d n) (labelBound : ℕ)
    (hlabels : ∀ vertex : Fin gadget.shape.vertexCount,
      (signatureEncoding (gadget.shape.arity vertex)).size
        (gadget.signature vertex) ≤ labelBound) :
    (rawBackedBitEncoding signatureEncoding).size gadget ≤
      (2001 * (((2 * labelBound + 5) * 1001 + 1) ^ 3)) *
        (gadget.itemCount + 1) ^ 9 := by
  let u := (gadget.itemCount + 1) ^ 3
  let M := (2 * labelBound + 5) * 1001 + 1
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Nat.one_le_pow 3 _ (by omega)
  have hinner : 1000 * u + 1 ≤ 1001 * u := by
    calc
      1000 * u + 1 ≤ 1000 * u + u :=
        Nat.add_le_add_left hu _
      _ = 1001 * u := by ring
  have houter :
      (2 * labelBound + 5) * (1000 * u + 1) + 1 ≤ M * u := by
    calc
      _ ≤ (2 * labelBound + 5) * (1001 * u) + u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hinner) hu
      _ = M * u := by dsimp [M]; ring
  have hraw := rawBacked_size_le_of_bounded_labels
    signatureEncoding gadget labelBound hlabels
  calc
    (rawBackedBitEncoding signatureEncoding).size gadget ≤
        2001 * ((2 * labelBound + 5) * (1000 * u + 1) + 1) ^ 3 :=
      hraw
    _ ≤ 2001 * (M * u) ^ 3 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left houter 3)
    _ = (2001 * M ^ 3) * (gadget.itemCount + 1) ^ 9 := by
      dsimp [u]
      ring

end SymPlGH.Diagram.OrderedGadget
