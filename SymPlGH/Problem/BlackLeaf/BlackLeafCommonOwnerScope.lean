module

public import SymPlGH.Problem.BlackLeaf.BlackLeafOwnerSlotCheck
public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Bind both retiring factors to one physical occurrence chart

The old host and the carried tip supply their original marked
slots. A replay alias keeps its old name. Both factors are bound
to the same chart before the occupied product is read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackLeafCommonOwnerScope := natBitEncoding
abbrev BlackLeafCommonOwnerScope.Names := listBitEncoding N_blackLeafCommonOwnerScope
open BlackLeafCommonOwnerScope
abbrev BlackLeafCommonOwnerScope.Labels := listBitEncoding labelOccurrenceBits
/-- The bit encoding of a pair of name lists. -/
abbrev blackLeafCommonOwnerScopeBits := prodBitEncoding Names Names
abbrev ScopeSource := prodBitEncoding (prodBitEncoding Labels Labels) Names
abbrev BlackLeafCommonOwnerScope.Directory := listBitEncoding blackLeafRecordSlotBits

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Raw" => OwnerCornerInstruction Kind a w cols
local notation "RawBits" => ownerCornerInstructionBits kindBits a w cols
local notation "Corners" => prodBitEncoding (listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => RawBits)))
  (ownerColumnBits cols)
local notation "State" => blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
local notation "Rows" => listBitEncoding (finitePiBitEncoding
  (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols))

/-- The input of the common owner scope. -/
abbrev BlackLeafCommonOwnerScopeInput (Kind : Type) (a w cols : ℕ) :=
  ((List LabelOccurrence × List LabelOccurrence) × List ℕ) ×
    ((List (Fin cols → OwnerCornerInstruction Kind a w cols) × OwnerColumn cols) × List BlackLeafRecordSlot)

local notation "Input" => prodBitEncoding ScopeSource (prodBitEncoding Corners Directory)
local notation "Output" => prodBitEncoding State blackLeafCommonOwnerScopeBits

/-- One shared chart fixes the support of the later sum over
private names. Its labels are exactly those of the two factors. -/
def blackLeafCommonOwnerScopeProgram : Program (BlackLeafCommonOwnerScopeInput Kind a w cols)
    (BlackLeafAddressedRecordState Kind a w cols × NativeNormScope) Input Output := by
  let labels := (projectFirst (prodBitEncoding Labels Labels) Names).comp
    (projectFirst ScopeSource (prodBitEncoding Corners Directory))
  let joined := (dedupFramedList labelOccurrenceBits).comp ((appendFramedList labelOccurrenceBits).comp labels)
  let seam := (projectSecond (prodBitEncoding Labels Labels) Names).comp
    (projectFirst ScopeSource (prodBitEncoding Corners Directory))
  let physical := projectSecond ScopeSource (prodBitEncoding Corners Directory)
  let rows := (projectFirst Corners Directory).comp physical
  let directory := (projectSecond Corners Directory).comp physical
  let bound := (ownerCornerRosterProgram kindBits).comp (joined.fanout rows)
  let paid := (projectFirst (ownerColumnRosterBits kindBits a w cols) nativeOccurrenceChartBits).comp bound
  let names := originalOwnerChartNamesProgram.comp joined
  exact (((projectFirst Rows (ownerColumnBits cols)).comp paid).fanout directory).fanout (seam.fanout names)

end SymPlGH.Record
