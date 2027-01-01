module

public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Complexity.SizeRelation

/-!
# Polynomial output size of actual positive gadget words

A finite generator table and a fixed palette give a uniform monomial
bound for the complete physical gadget printed from a framed word.
This is an encoded output-size theorem, not a TM2 constructor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Encoding

/-- A fixed base object and uniformly bounded letters give a linear
state-size envelope in the number of letters. -/
theorem base_mul_length_bound
    (base factor count : ℕ) :
    base + count * factor + 1 ≤
      (base + factor + 1) * (count + 1) := by
  have hx : base + 1 ≤ (base + 1) * (count + 1) := by
    simpa only [mul_one] using
      Nat.mul_le_mul_left (base + 1)
        (show 1 ≤ count + 1 by omega)
  have hy : count * factor ≤ factor * (count + 1) := by
    calc
      _ ≤ (count + 1) * factor :=
        Nat.mul_le_mul_right factor (Nat.le_succ count)
      _ = factor * (count + 1) := by ac_rfl
  calc
    base + count * factor + 1 =
        (base + 1) + count * factor := by omega
    _ ≤ (base + 1) * (count + 1) +
          factor * (count + 1) := Nat.add_le_add hx hy
    _ = (base + factor + 1) * (count + 1) := by ring

/-- Physical positive-word output length is polynomial in the
framed generator-letter input length, with all constant palette and
generator costs explicit. -/
theorem paletteFinitePositiveWordActual_polynomialOutputSize
    {F A : Type} [Field F] [Fintype A] {d : ℕ}
    (palette : Palette F d) (width : ℕ)
    (generators : A →
      {gadget : OrderedGadget F d (width + width) //
        gadget ∈ (paletteRectangularGadgetClass palette).allowed width width})
    (letterEncoding : BitEncoding A)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    PolynomialOutputSize
      (listBitEncoding letterEncoding)
      (rawBackedBitEncoding signatureEncoding)
      (fun word =>
        ((paletteRectangularGadgetClass palette).positiveWordActual
          width generators word).1) := by
  let S := paletteSignatureEncodedBound palette signatureEncoding
  let B := paletteGeneratorItemBound palette width generators
  let D := 2001 * (((2 * S + 5) * 1001 + 1) ^ 3)
  let C := 4 * width + B + 1
  refine ⟨D * C ^ 9, 9, ?_⟩
  intro word
  let gadget := ((paletteRectangularGadgetClass palette).positiveWordActual
    width generators word).1
  let inputSize := (listBitEncoding letterEncoding).size word
  have hlen : word.length ≤ inputSize :=
    length_le_listBitEncodingSize letterEncoding word
  have hstruct : gadget.itemCount ≤
      4 * width + word.length * B :=
    (paletteRectangularGadgetClass palette).positiveWordActual_itemCount_le_uniform
      width generators word B (by
        intro a
        exact Finset.le_sup
          (s := (Finset.univ : Finset A))
          (f := fun a => (generators a).1.itemCount)
          (Finset.mem_univ a))
  have hbase : gadget.itemCount + 1 ≤ C * (inputSize + 1) := by
    calc
      gadget.itemCount + 1 ≤
          4 * width + word.length * B + 1 :=
        Nat.add_le_add_right hstruct 1
      _ ≤ C * (word.length + 1) := by
        simpa only [C] using
          base_mul_length_bound (4 * width) B word.length
      _ ≤ C * (inputSize + 1) :=
        Nat.mul_le_mul_left C (Nat.add_le_add_right hlen 1)
  have hlabel : ∀ vertex : Fin gadget.shape.vertexCount,
      (signatureEncoding (gadget.shape.arity vertex)).size
        (gadget.signature vertex) ≤ S := by
    let actual :=
      (paletteRectangularGadgetClass palette).positiveWordActual
        width generators word
    obtain ⟨_hplanar, cert, _hstandard⟩ := actual.2
    intro vertex
    exact cert.signature_encodedSize_le signatureEncoding vertex
  have hraw := rawBacked_size_le_monomial_of_bounded_labels
    signatureEncoding gadget S hlabel
  change (rawBackedBitEncoding signatureEncoding).size gadget ≤
    (D * C ^ 9) * (inputSize + 1) ^ 9
  calc
    (rawBackedBitEncoding signatureEncoding).size gadget ≤
        D * (gadget.itemCount + 1) ^ 9 := hraw
    _ ≤ D * (C * (inputSize + 1)) ^ 9 :=
      Nat.mul_le_mul_left D (Nat.pow_le_pow_left hbase 9)
    _ = (D * C ^ 9) * (inputSize + 1) ^ 9 := by
      exact (congrArg (D * ·) (mul_pow C (inputSize + 1) 9)).trans
        (mul_assoc D (C ^ 9) ((inputSize + 1) ^ 9)).symm

end SymPlGH.Bridge
