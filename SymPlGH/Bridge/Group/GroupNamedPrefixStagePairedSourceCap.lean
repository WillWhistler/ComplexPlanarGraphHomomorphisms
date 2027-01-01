module

public import SymPlGH.Bridge.Group.GroupNamedPrefixStageSourceCap
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageCappedFold
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageClientActual
public import SymPlGH.Bridge.Group.GroupActualPrefixRecordSourceBound
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageSourceCap
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageCapInputClientActual
public import SymPlGH.Bridge.Group.GroupNamedPrefixStageCappedFold
/-!
# Source-paid inner and outer caps for prefix-record stages

One degree-18 unary cap bounds every actual gadget state and every
inner charged-passage prefix. A second fixed-coefficient degree-18
cap pays for the complete product encoding of that inner cap and a
gadget state.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- Fixed coefficient for a degree-18 cap on the encoded pair of
inner cap and actual gadget. -/
noncomputable def prefixStagePairedSourceCapCoefficient
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  5 * core.prefixStageSourceCapCoefficient signatureEncoding + 5

/-- Print a unary outer cap from the complete initial tensor code. -/
noncomputable def prefixStagePairedSourceCapProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d) ℕ
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
    (core.prefixStagePairedSourceCapCoefficient signatureEncoding) 18

/-- The paired prefix stage source cap program computes the source cap. -/
@[simp] theorem prefixStagePairedSourceCapProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) :
    (core.prefixStagePairedSourceCapProgram signatureEncoding).run
      source =
      core.prefixStagePairedSourceCapCoefficient signatureEncoding *
        ((twoPortAnyWidthGadgetBitEncoding signatureEncoding).size
          source + 1)^18 := by
  simp [prefixStagePairedSourceCapProgram]

end GroupNamedActualRecordCore

end SymPlGH.Bridge
