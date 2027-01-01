module

public import SymPlGH.Problem.Folded.FoldedWhiteRootReplay
public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf

/-!
# Replay the decorated root roster from the numbered checkerboard

All five root handlers use their original flags and the same
next-clock crosswalk. The local handles supplied by the paid
fringe writers determine the added decorations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

/-- A root roster: rows of decorated slots. -/
abbrev RootRoster := List (List DecoratedRootSlot)
/-- The bit encoding of `RootRoster`. -/
abbrev rootRosterBits : BitEncoding RootRoster := listBitEncoding (listBitEncoding physicalRootPortBits)

abbrev N_fieldedRootRosterReplay := natBitEncoding
abbrev FieldedRootRosterReplay.Step := fieldedCheckerboardStepBits
open FieldedRootRosterReplay
abbrev Rows_fieldedRootRosterReplay := rootRosterBits
abbrev FieldedRootRosterReplay.Tick := prodBitEncoding Rows_fieldedRootRosterReplay Step
abbrev FieldedRootRosterReplay.Grafts := listBitEncoding (prodBitEncoding N_fieldedRootRosterReplay N_fieldedRootRosterReplay)

section Moves

variable (blackBigon : Program (RootRoster × FieldedCheckerboardStep) (List (ℕ × ℕ)) Tick Grafts)
  (blackLeaf foldedWhite : Program (RootRoster × FieldedCheckerboardStep) ℕ Tick N_fieldedRootRosterReplay)

def degreeTwoRootMove : Program (RootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_fieldedRootRosterReplay :=
  let move := degreeTwoStepRootRosterProgram.comp (swapProduct Rows_fieldedRootRosterReplay Step)
  (projectSecond (listBitEncoding physicalRootPortBits) Rows_fieldedRootRosterReplay).comp move

def bigonRootMove (grafts : Program (RootRoster × FieldedCheckerboardStep) (List (ℕ × ℕ)) Tick Grafts) :
    Program (RootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_fieldedRootRosterReplay :=
  bigonStepRootRosterProgram.comp (((projectSecond Rows_fieldedRootRosterReplay Step).fanout grafts).fanout (projectFirst Rows_fieldedRootRosterReplay Step))

def leafRootMove (move : Program (FieldedCheckerboardStep × (ℕ × RootRoster)) RootRoster
    (prodBitEncoding Step (prodBitEncoding N_fieldedRootRosterReplay Rows_fieldedRootRosterReplay)) Rows_fieldedRootRosterReplay)
    (fringe : Program (RootRoster × FieldedCheckerboardStep) ℕ Tick N_fieldedRootRosterReplay) :
    Program (RootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_fieldedRootRosterReplay :=
  move.comp ((projectSecond Rows_fieldedRootRosterReplay Step).fanout (fringe.fanout (projectFirst Rows_fieldedRootRosterReplay Step)))

def FieldedRootRosterReplay.rootMoves : Fin 5 → Program (RootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_fieldedRootRosterReplay
  | ⟨0,_⟩ => degreeTwoRootMove
  | ⟨1,_⟩ => bigonRootMove blackBigon
  | ⟨2,_⟩ => leafRootMove blackLeafStepRootRosterProgram blackLeaf
  | ⟨3,_⟩ => bigonRootMove (constant Tick Grafts [])
  | ⟨4,_⟩ => leafRootMove foldedWhiteStepRootRosterProgram foldedWhite

/-- The chronological driver selects one of the five costed root
moves from the row printed by the original checkerboard schedule. -/
def fieldedCheckerboardRootMoveProgram :
    Program (RootRoster × FieldedCheckerboardStep) RootRoster Tick Rows_fieldedRootRosterReplay :=
  fieldedCheckerboardMoveProgram Rows_fieldedRootRosterReplay (rootMoves blackBigon blackLeaf foldedWhite) []

end Moves

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

variable (blackBigon : Program (RootRoster × FieldedCheckerboardStep) (List (ℕ × ℕ)) Tick Grafts)
  (blackLeaf foldedWhite : Program (RootRoster × FieldedCheckerboardStep) ℕ Tick N_fieldedRootRosterReplay)

end SymPlGH.Record
