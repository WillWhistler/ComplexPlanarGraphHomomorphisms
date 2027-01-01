module

public import SymPlGH.Bridge.Group.GroupNamedProductCappedFold
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Polynomial product-fold cap from the complete input code

The fixed named product box has constant item count, and every actual
palette label has fixed encoded length.  A degree-nine unary monomial
in the complete host code and unary merge count bounds each physical
prefix if the initial item count is bounded by its code length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical
set_option maxHeartbeats 1000000

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- The bit encoding of `AnyWidthGadget F d × ℕ`. -/
noncomputable def namedProductSourceEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (AnyWidthGadget F d × ℕ) :=
  prodBitEncoding (anyWidthGadgetBitEncoding signatureEncoding)
    unaryNatBitEncoding

/-- The coefficient of the polynomial product-fold cap. -/
noncomputable def namedProductCapCoefficient
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2001 * (((2 * paletteSignatureEncodedBound palette
      signatureEncoding + 5) * 1001 + 1) ^ 3)) *
    (core.box.gadget.itemCount+2)^9

/-- A standard TM2 prints the unary product-fold cap from only the
complete initial gadget code and the unary merge count. -/
noncomputable def namedProductSourceCapProgram
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d × ℕ) ℕ
      (namedProductSourceEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (namedProductSourceEncoding signatureEncoding)
    (namedProductCapCoefficient core signatureEncoding) 9

/-- The product source cap program computes the product cap. -/
@[simp] theorem namedProductSourceCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : AnyWidthGadget F d × ℕ) :
    (namedProductSourceCapProgram core signatureEncoding).run source =
      namedProductCapCoefficient core signatureEncoding *
        ((namedProductSourceEncoding signatureEncoding).size
          source+1)^9 := by
  simp [namedProductSourceCapProgram]

private theorem unitList_eq_replicate (entries : List Unit) :
    entries = List.replicate entries.length () := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases entry
      change () :: rest = () :: List.replicate rest.length ()
      exact congrArg (List.cons ()) ih

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

end SymPlGH.Bridge
