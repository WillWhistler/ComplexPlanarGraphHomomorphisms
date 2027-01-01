module

public import SymPlGH.Bridge.Group.GroupNamedProductSourceCap
public import SymPlGH.Bridge.Group.GroupActualPrefixRecordSourceBound
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageSourceCap
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageSourceCap
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Product-fold cap paid by the original tensor code

The original circle-free tensor code bounds every actual intermediate
product circuit, even when the completed proper-prefix record has
isolated circles. One fixed degree-eighteen unary monomial is therefore
a cap for the whole physical product fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- Fixed coefficient for the product circuit's complete-code cap. -/
noncomputable def productSourceCapCoefficient
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2001 * (((2 * paletteSignatureEncodedBound palette
    signatureEncoding + 5) * 1001 + 1)^3)) *
    (core.readout.gadget.itemCount +
      cyclicPassageGateItemBudget core.charged +
      core.box.gadget.itemCount + 2)^9

/-- The complete original tensor code prints the product cap in
unary using one fixed standard-TM2 program. -/
noncomputable def productSourceCapProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d) ℕ
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
    (core.productSourceCapCoefficient signatureEncoding) 18

/-- The product source cap program computes the product source cap. -/
@[simp] theorem productSourceCapProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) :
    (core.productSourceCapProgram signatureEncoding).run source =
      core.productSourceCapCoefficient signatureEncoding *
        ((twoPortAnyWidthGadgetBitEncoding signatureEncoding).size
          source + 1)^18 := by
  simp [productSourceCapProgram]

end GroupNamedActualRecordCore

end SymPlGH.Bridge
