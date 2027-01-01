module

public import SymPlGH.Problem.BlackLeaf.BlackLeafGroupedOwner
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Write the placed owner of an ordered host group

The archived leaves are already in the order chosen by the
original paid sort. Each product row has an older leaf owner
and the right-hand group built just before it. The old
occurrence catalogue and the terminal unit are reused.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

abbrev N_blackLeafHostOwnerProduct := natBitEncoding
abbrev Pair_blackLeafHostOwnerProduct := prodBitEncoding N_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct
abbrev BlackLeafHostOwnerProduct.Names := listBitEncoding N_blackLeafHostOwnerProduct
open BlackLeafHostOwnerProduct
abbrev BlackLeafHostOwnerProduct.Step := prodBitEncoding Pair_blackLeafHostOwnerProduct Pair_blackLeafHostOwnerProduct

local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "RowBits" => finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding RowBits
local notation "Roster" => (List Row × ℕ)
local notation "RosterBits" => prodBitEncoding Rows N_blackLeafHostOwnerProduct
local notation "Input" => prodBitEncoding RosterBits Names
local notation "emit" => blackLeafGroupedOwnerRowProgram (a := a) kindBits kinds ports
local notation "row" => blackLeafGroupedOwnerRow (a := a) kinds ports

def hostOwnerProductParentProgram : Program ((ℕ × ℕ) × ℕ) ℕ
    (prodBitEncoding Pair_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct) N_blackLeafHostOwnerProduct := by
  let chart := projectFirst Pair_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct
  let index := projectSecond Pair_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct
  let distance := add.comp (((projectFirst N_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct).comp chart).fanout index)
  let earlier := subtract.comp (distance.fanout (constant (prodBitEncoding Pair_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct) N_blackLeafHostOwnerProduct 1))
  let empty := (projectSecond N_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct).comp chart
  let first := equal.comp (index.fanout (constant (prodBitEncoding Pair_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct) N_blackLeafHostOwnerProduct 0))
  exact (selectByBool N_blackLeafHostOwnerProduct).comp (first.fanout (empty.fanout earlier))

def hostOwnerProductRowProgram : Program ((ℕ × ℕ) × (ℕ × ℕ)) Row Step RowBits :=
  let chart := projectFirst Pair_blackLeafHostOwnerProduct Pair_blackLeafHostOwnerProduct
  let item := projectSecond Pair_blackLeafHostOwnerProduct Pair_blackLeafHostOwnerProduct
  let index := (projectFirst N_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct).comp item
  let leaf := (projectSecond N_blackLeafHostOwnerProduct N_blackLeafHostOwnerProduct).comp item
  let parent := hostOwnerProductParentProgram.comp (chart.fanout index)
  (emit).comp (leaf.fanout parent)

/-- Name the old empty owner and every placed leaf by its
literal older owner address. The array receives one new COPY
column bundle per source fringe in the printed order. -/
def blackLeafHostOwnerProductProgram : Program (Roster × List ℕ) Roster Input RosterBits := by
  let before := projectFirst RosterBits Names
  let members := projectSecond RosterBits Names
  let rows := (projectFirst Rows N_blackLeafHostOwnerProduct).comp before
  let empty := (projectSecond Rows N_blackLeafHostOwnerProduct).comp before
  let size := (lengthFramedList RowBits).comp rows
  let chart := size.fanout empty
  let count := (lengthFramedList N_blackLeafHostOwnerProduct).comp members
  let reverse := (reverseFramedList N_blackLeafHostOwnerProduct).comp members
  let enumerated := (enumerateFramedList N_blackLeafHostOwnerProduct).comp reverse
  let copied := (retainedWordRow (hostOwnerProductRowProgram (a := a) kindBits kinds ports)).comp (chart.fanout
      enumerated)
  let whole := (appendFramedList RowBits).comp (rows.fanout copied)
  let root := hostOwnerProductParentProgram.comp (chart.fanout count)
  exact whole.fanout root

end SymPlGH.Record
