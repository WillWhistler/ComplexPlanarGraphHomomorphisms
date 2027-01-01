module

public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedReceipt
public import SymPlGH.Problem.BlackLeaf.BlackLeafReplaySewnInput

/-!
# Read the detached receipt from the selected sewn norm
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Context Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (bits : BitEncoding Context)

abbrev N_blackLeafReplaySewnSelection := natBitEncoding
abbrev BlackLeafReplaySewnSelection.Tip := blackLeafNumberedTipBits
open BlackLeafReplaySewnSelection
abbrev BlackLeafReplaySewnSelection.Choice := prodBitEncoding Tip N_blackLeafReplaySewnSelection
private abbrev Paid := blackLeafStackRuntimeOutputBits
private abbrev Stack := blackLeafStackRuntimeInputBits
private abbrev Head := blackBigonStackRetainedOutputBits
private abbrev Reply := prodBitEncoding Paid N_blackLeafReplaySewnSelection
local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "OwnerBits" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Client" => prodBitEncoding bits OwnerBits
local notation "Prepared" => prodBitEncoding (Client) Paid

variable (select : Program (Context × BlackLeafOwnerQuery Kind a w cols) (Option (BlackLeafNumberedTip × ℕ))
  (prodBitEncoding bits (blackLeafOwnerQueryBits kindBits)) (optionBitEncoding Choice))

end SymPlGH.Record
