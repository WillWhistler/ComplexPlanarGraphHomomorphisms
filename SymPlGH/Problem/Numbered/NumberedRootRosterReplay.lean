module

public import SymPlGH.Problem.Fielded.FieldedRootRosterBound

/-!
# Replay the root table with a live allocation register

Each move uses the next unused fringe numeral carried by its
actual input state. The same move updates the register by its
number of directory appends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

/-- A root roster together with its live allocation register. -/
abbrev NumberedRootRoster := RootRoster × ℕ
/-- The bit encoding of `NumberedRootRoster`, as pairs of `rootRosterBits` and `natBitEncoding`. -/
abbrev numberedRootRosterBits : BitEncoding NumberedRootRoster := prodBitEncoding rootRosterBits natBitEncoding

abbrev N_numberedRootRosterReplay := natBitEncoding
abbrev B_numberedRootRosterReplay := boolBitEncoding
abbrev Rows_numberedRootRosterReplay := rootRosterBits
abbrev State_numberedRootRosterReplay := numberedRootRosterBits
abbrev NumberedRootRosterReplay.Step := fieldedCheckerboardStepBits
open NumberedRootRosterReplay
abbrev NumberedRootRosterReplay.Tick := prodBitEncoding State_numberedRootRosterReplay Step
abbrev NumberedRootRosterReplay.Grafts := listBitEncoding (prodBitEncoding N_numberedRootRosterReplay N_numberedRootRosterReplay)

abbrev NumberedRootRosterReplay.roots := (projectFirst Rows_numberedRootRosterReplay N_numberedRootRosterReplay).comp (projectFirst State_numberedRootRosterReplay Step)
abbrev NumberedRootRosterReplay.fresh := (projectSecond Rows_numberedRootRosterReplay N_numberedRootRosterReplay).comp (projectFirst State_numberedRootRosterReplay Step)
abbrev NumberedRootRosterReplay.row := projectSecond State_numberedRootRosterReplay Step

def NumberedRootRosterReplay.after (count : ℕ) : Program (NumberedRootRoster × FieldedCheckerboardStep) ℕ Tick N_numberedRootRosterReplay :=
  add.comp (fresh.fanout (constant Tick N_numberedRootRosterReplay count))

def afterFolded : Program (NumberedRootRoster × FieldedCheckerboardStep) ℕ Tick N_numberedRootRosterReplay := by
  let marks := foldedWhiteStepSlotsProgram.comp row
  let rest := (projectSecond N_numberedRootRosterReplay (prodBitEncoding N_numberedRootRosterReplay (prodBitEncoding N_numberedRootRosterReplay B_numberedRootRosterReplay))).comp marks
  let tail := (projectSecond N_numberedRootRosterReplay (prodBitEncoding N_numberedRootRosterReplay B_numberedRootRosterReplay)).comp rest
  let terminal := (projectSecond N_numberedRootRosterReplay B_numberedRootRosterReplay).comp tail
  exact (selectByBool N_numberedRootRosterReplay).comp (terminal.fanout (fresh.fanout (after 1)))

def bigonRoots (grafts : Program (NumberedRootRoster × FieldedCheckerboardStep) (List (ℕ×ℕ)) Tick Grafts) :
    Program (NumberedRootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_numberedRootRosterReplay :=
  bigonStepRootRosterProgram.comp ((row.fanout grafts).fanout roots)

def leafRoots (move : Program (FieldedCheckerboardStep × (ℕ × RootRoster)) RootRoster
    (prodBitEncoding Step (prodBitEncoding N_numberedRootRosterReplay Rows_numberedRootRosterReplay)) Rows_numberedRootRosterReplay) :
    Program (NumberedRootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_numberedRootRosterReplay :=
  move.comp (row.fanout (fresh.fanout roots))

def numberedRootMoves : Fin 5 → Program (NumberedRootRoster × FieldedCheckerboardStep) NumberedRootRoster Tick
    State_numberedRootRosterReplay
  | ⟨0,_⟩ => ((projectSecond (listBitEncoding physicalRootPortBits) Rows_numberedRootRosterReplay).comp
      (degreeTwoStepRootRosterProgram.comp (row.fanout roots))).fanout fresh
  | ⟨1,_⟩ => (bigonRoots (blackBigonStepGraftsProgram.comp (row.fanout fresh))).fanout (after 2)
  | ⟨2,_⟩ => (leafRoots blackLeafStepRootRosterProgram).fanout (after 1)
  | ⟨3,_⟩ => (bigonRoots (constant Tick Grafts [])).fanout fresh
  | ⟨4,_⟩ => (leafRoots foldedWhiteStepRootRosterProgram).fanout afterFolded

/-- The numbered dispatcher stores both the successor root
roster and the next free numeral. -/
def fieldedCheckerboardNumberedRootMoveProgram :
    Program (NumberedRootRoster × FieldedCheckerboardStep) NumberedRootRoster Tick State_numberedRootRosterReplay :=
  fieldedCheckerboardMoveProgram State_numberedRootRosterReplay numberedRootMoves ([],0)

attribute [local irreducible] blackBigonStepGraftsProgram foldedWhiteStepSlotsProgram
  degreeTwoStepRootRosterProgram bigonStepRootRosterProgram blackLeafStepRootRosterProgram
      foldedWhiteStepRootRosterProgram

end SymPlGH.Record
