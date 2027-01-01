module

public import SymPlGH.Bridge.Group.GroupSelectedPrefixRotationPrinter
public import SymPlGH.Bridge.Group.GroupSelectedPrefixStageCounts

/-!
# First selected-prefix cut from the actual host code

The machine reads the host boundary width from its complete code,
uses the unary stage number to recover the physical suffix length,
and performs that many cyclic rotations. No separate physical arity
or suffix count is supplied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- Print the first cyclic cut in a selected-prefix record stage
from the raw-backed host code and a unary selected-slot number. -/
noncomputable def selectedPrefixShiftFromHostPrinter (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d × ℕ) (AnyWidthGadget F d)
      (prodBitEncoding (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let host := projectFirst gadgetEncoding unaryNatBitEncoding
  let counts := selectedPrefixStageCutCountsFromHost k signatureEncoding
  let shiftCount :=
    (projectFirst unaryNatBitEncoding unaryNatBitEncoding).comp counts
  exact (anyWidthRotateNProgramRawBacked signatureEncoding).comp
    (host.fanout shiftCount)

omit [Field F] in
/-- The prefix shift printer rotates the host by the computed amount. -/
@[simp] theorem selectedPrefixShiftFromHostPrinter_run
    (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) (m : ℕ) :
    (selectedPrefixShiftFromHostPrinter k signatureEncoding).run
        (host, m) =
      host.rotateN ((host.1-m*(k+1))-(m+1)) := by
  simp [selectedPrefixShiftFromHostPrinter]

omit [Field F] in
/-- The selected prefix shift keeps the width of the host. -/
theorem selectedPrefixShiftFromHostPrinter_width
    (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : AnyWidthGadget F d) (m : ℕ) :
    ((selectedPrefixShiftFromHostPrinter k signatureEncoding).run
      (host, m)).1 = host.1 := by
  rw [selectedPrefixShiftFromHostPrinter_run]
  rfl

end SymPlGH.Bridge
