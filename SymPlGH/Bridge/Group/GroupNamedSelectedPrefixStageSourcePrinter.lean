module

public import SymPlGH.Bridge.Group.GroupSelectedPrefixShiftSourcePrinter
public import SymPlGH.Bridge.Group.GroupNamedRecordCableSourcePrinter

/-!
# One source-paid selected-prefix record stage

The machine rotates the later physical suffix to the front, adds one
actual charged record cable with a unary passage count, and restores
the original physical boundary order. All cyclic cut counts are read
from the complete host code and the unary stage number.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

namespace GroupNamedActualRecordCore

variable {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)

/-- A standard-TM2 program for one selected physical slot. The
two-port host certificate and both intermediate width certificates
are erased from their encoded words. -/
noncomputable def selectedPrefixStageSourcePrinter
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d × ℕ)
      (AnyWidthGadget F d)
      (prodBitEncoding
        (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let twoPortEncoding := twoPortAnyWidthGadgetBitEncoding signatureEncoding
  let host := projectFirst twoPortEncoding unaryNatBitEncoding
  let stage := projectSecond twoPortEncoding unaryNatBitEncoding
  let rawHost := (Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => 1 < gadget.1)).comp host
  let source := rawHost.fanout stage
  let shifted := (selectedPrefixShiftFromHostPrinter k
    signatureEncoding).comp source
  have hwide : ∀ input : TwoPortAnyWidthGadget F d × ℕ,
      1 < (shifted.run input).1 := by
    intro input
    have hwidth := selectedPrefixShiftFromHostPrinter_width
      k signatureEncoding input.1.val input.2
    change (shifted.run input).1 = input.1.val.1 at hwidth
    have htwo := input.1.property
    omega
  let shiftedTyped := shifted.certifyOutput
    (predicate := fun gadget : AnyWidthGadget F d => 1 < gadget.1)
    hwide
  let inner := (core.recordCableSourcePrinter hk
    signatureEncoding).comp (shiftedTyped.fanout stage)
  let counts := (selectedPrefixStageCutCountsFromHost k
    signatureEncoding).comp source
  let restore := (projectSecond unaryNatBitEncoding
    unaryNatBitEncoding).comp counts
  exact (anyWidthRotateNProgramRawBacked signatureEncoding).comp
    (inner.fanout restore)

/-- The selected-stage machine passes its source-paid cut counts and
shifted host code to the fixed actual cable printer. -/
theorem selectedPrefixStageSourcePrinter_run
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) (m : ℕ) :
    (core.selectedPrefixStageSourcePrinter hk signatureEncoding).run
      (source, m) =
    (anyWidthRotateNProgramRawBacked signatureEncoding).run
      ((core.recordCableSourcePrinter hk signatureEncoding).run
        (⟨(selectedPrefixShiftFromHostPrinter k
          signatureEncoding).run (source.val, m),
            by have hw := selectedPrefixShiftFromHostPrinter_width
                 k signatureEncoding source.val m
               rw [hw]
               exact source.property⟩, m),
        ((selectedPrefixStageCutCountsFromHost k
          signatureEncoding).run (source.val, m)).2) := by
  rfl

/-- Every printed selected-prefix stage remains a valid two-port
host, including on inputs outside the exact physical-stage shape. -/
theorem selectedPrefixStageSourcePrinter_width_two
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d × ℕ) :
    1 < ((core.selectedPrefixStageSourcePrinter hk
      signatureEncoding).run source).1 := by
  have hrun := core.selectedPrefixStageSourcePrinter_run
    hk signatureEncoding source.1 source.2
  rw [hrun]
  change 1 < ((core.recordCableSourcePrinter hk signatureEncoding).run
    (⟨(selectedPrefixShiftFromHostPrinter k signatureEncoding).run
      (source.1.val, source.2), by
        have hw := selectedPrefixShiftFromHostPrinter_width k
          signatureEncoding source.1.val source.2
        rw [hw]
        exact source.1.property⟩, source.2)).1
  exact core.recordCableSourcePrinter_width_two hk signatureEncoding _


/-- The selected-prefix stage as a total client on proof-erased
two-port states. -/
noncomputable def selectedPrefixStageClient
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d × ℕ)
      (TwoPortAnyWidthGadget F d)
      (prodBitEncoding
        (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding) :=
  (core.selectedPrefixStageSourcePrinter hk
    signatureEncoding).certifyOutput
      (predicate := fun gadget : AnyWidthGadget F d => 1 < gadget.1)
      (core.selectedPrefixStageSourcePrinter_width_two hk signatureEncoding)

/-- The selected prefix stage client computes the selected prefix stage source. -/
@[simp] theorem selectedPrefixStageClient_run_val
    (hk : 1 ≤ k)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d × ℕ) :
    ((core.selectedPrefixStageClient hk
      signatureEncoding).run source).val =
      (core.selectedPrefixStageSourcePrinter hk
        signatureEncoding).run source := rfl

end GroupNamedActualRecordCore

end SymPlGH.Bridge
