module

public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows
public import SymPlGH.Problem.Initial.InitialFringeDirectory
public import SymPlGH.Problem.Initial.InitialPhysicalRootVisits
public import SymPlGH.Problem.BlackLeaf.BlackLeafNormOperand

/-!
# The initial owner at an original decoder

A physical root selects the decoder's original word handle. The
row writer binds the selected owner's local slots using its own
ordered template occurrence. Other word addresses remain in place.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeRailPiece

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Names := listBitEncoding N
private abbrev Occ := listBitEncoding labelOccurrenceBits

/-- The initial owner record of a decoder. -/
abbrev InitialDecoderOwnerRecord (Kind : Type) (a w cols : ℕ) :=
  (OwnerColumnRoster Kind a w cols × (ℕ × List ℕ)) × BlackLeafRecordSlot

/-- The bit encoding of `InitialDecoderOwnerRecord Kind a w cols`. -/
abbrev initialDecoderOwnerRecordBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (InitialDecoderOwnerRecord Kind a w cols) :=
  prodBitEncoding (prodBitEncoding (ownerColumnRosterBits kindBits a w cols) nativeOccurrenceChartBits)
    blackLeafRecordSlotBits

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

local notation "RootBits" => ownerColumnBits cols
local notation "InputBits" => prodBitEncoding originalDecoderOccurrencesBits (prodBitEncoding addressedWordBits RootBits)
local notation "OutputBits" => initialDecoderOwnerRecordBits kindBits a w cols

end SymPlGH.Record
