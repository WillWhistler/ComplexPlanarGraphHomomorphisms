module

public import SymPlGH.Bridge.Group.GroupNamedPrefixStageCappedFold
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageIndexProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageClientActual
public import SymPlGH.Bridge.Group.GroupActualPrefixRecordSourceBound
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
/-!
# A unary cap computed from the original tensor code

The original circle-free tensor code bounds every actual
proper-prefix stage. The fixed palette and actual gate resource bundle
determine one coefficient for a degree-eighteen unary monomial.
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

/-- Fixed coefficient for a source-paid degree-eighteen cap on every
actual prefix-record stage. -/
noncomputable def prefixStageSourceCapCoefficient
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2001 * (((2 * paletteSignatureEncodedBound palette
    signatureEncoding + 5) * 1001 + 1) ^ 3)) *
    (core.readout.gadget.itemCount +
      cyclicPassageGateItemBudget core.charged + 2)^9

/-- The original complete two-port code prints one unary cap for all
actual proper-prefix stages. -/
noncomputable def prefixStageSourceCapProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d) ℕ
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
    (core.prefixStageSourceCapCoefficient signatureEncoding) 18

/-- The prefix stage source cap program returns the cap coefficient times the 18th power of one
    more than the source size. -/
@[simp] theorem prefixStageSourceCapProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) :
    (core.prefixStageSourceCapProgram signatureEncoding).run source =
      core.prefixStageSourceCapCoefficient signatureEncoding *
        ((twoPortAnyWidthGadgetBitEncoding signatureEncoding).size
          source + 1)^18 := by
  simp [prefixStageSourceCapProgram]

end GroupNamedActualRecordCore

end SymPlGH.Bridge
