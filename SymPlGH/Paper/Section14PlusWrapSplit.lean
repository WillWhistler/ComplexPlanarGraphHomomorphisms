module

public import SymPlGH.Paper.Section14PlusWrapSlotProgram
public import SymPlGH.Paper.Section14PlusWrapBounds
public import SymPlGH.Paper.Section14RecordPlusDecoRunTrace
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts

/-! One level of the simultaneous subdivision of the references to a compressed word. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record

/-- Source program, table of flattened addresses and table of lengths of flattened
words. Both tables are indexed by the original nodes. -/
abbrev CutDB := WordProgram × List ℕ × List ℕ

/-- A reference, its path in the ribbon and the cuts relative to its current interval. -/
abbrev CutJob := (ℕ × Bool) × Occ × List ℕ

abbrev cutDBB : BitEncoding CutDB := prodBitEncoding (listBitEncoding wordNodeBits) (prodBitEncoding LNB LNB)
abbrev cutJobB : BitEncoding CutJob := prodBitEncoding (prodBitEncoding NB BB)
  (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB) LNB)
abbrev cutJobsB : BitEncoding (List CutJob) := listBitEncoding cutJobB

def cutBefore (m : ℕ) (cuts : List ℕ) := cuts.filter fun c => decide (c < m)
def cutAfter (m : ℕ) (cuts : List ℕ) :=
  (cuts.filter fun c => decide (m < c)).map (· - m)

/-- Expand a task at most one level, keeping a finished block in place. -/
def cutChildren (db : CutDB) (z : CutJob) : List CutJob :=
  let i := z.1.1
  let b := z.1.2
  let a := z.2.1
  let cuts := z.2.2
  let X := db.2.1.getD i 0
  if cuts.any (fun c => decide (0 < c ∧ c < db.2.2.getD i 0)) then
    match db.1.getD i .empty with
    | .cat x y =>
      if b then
        let m := db.2.2.getD y 0
        [((y, true), catAddress X 1 a, cutBefore m cuts),
         ((x, true), catAddress X 0 a, cutAfter m cuts)]
      else
        let m := db.2.2.getD x 0
        [((x, false), catAddress X 0 a, cutBefore m cuts),
         ((y, false), catAddress X 1 a, cutAfter m cuts)]
    | .dual x => [((x, !b), dualAddress X a, cuts)]
    | _ => [z]
  else [z]

/-- List of tasks after `f` levels. -/
def cutLayer (db : CutDB) : ℕ → CutJob → List CutJob
  | 0, z => [z]
  | f+1, z => (cutChildren db z).flatMap (cutLayer db f)

def cutWave (db : CutDB) (l : List CutJob) := l.flatMap (cutChildren db)

end SymPlGH.Paper.Section14Composite
