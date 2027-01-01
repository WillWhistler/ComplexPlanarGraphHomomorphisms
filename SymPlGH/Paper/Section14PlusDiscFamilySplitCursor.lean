module

public import SymPlGH.Paper.Section14PlusDiscFamilySplit
public import SymPlGH.Paper.Section14RecordPlusDecoRunTrace

/-! Single descent computing a split of a symbolic string, retaining the two lists of ports. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)

/-- Remaining distance, unprocessed suffix, completed prefix. -/
abbrev SplitCursor := ℕ × List (ℕ × Bool) × List (ℕ × Bool)

abbrev splitCursorB : BitEncoding SplitCursor := prodBitEncoding NB (prodBitEncoding RB RB)
abbrev splitSourceB : BitEncoding (WordProgram × List ℕ) := prodBitEncoding programBits LNB

/-- Move a whole port to the prefix or replace one port with its children.
At a cut of zero skip empty ports before stopping, as in `splitL`. -/
def splitTick (W : WordProgram) (lens : List ℕ) (s : SplitCursor) : SplitCursor :=
  match s.2.1 with
  | [] => s
  | q :: tail =>
    let m := lens.getD q.1 0
    if m ≤ s.1 then (s.1 - m, tail, s.2.2 ++ [q])
    else if s.1 = 0 then s else (s.1, childPorts W q ++ tail, s.2.2)

/-- The result at a cursor. -/
def splitResult (s : SplitCursor) := (s.2.2, s.2.1)

end SymPlGH.Paper.Section14Record
