module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram
public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Statement.ScalarLedgerBitBounds

/-!
# Read the inverse-order factors from the chronological tape

Both kinds of bigon and the black leaf contribute the inverse
order of the physical corner algebra. The folded white leaf
contributes it when closing the two-corner host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.TwoSorted

private abbrev B := boolBitEncoding
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Stages := listBitEncoding Step
private abbrev Tick := prodBitEncoding B Step
private abbrev N := natBitEncoding

private def terminalMark : Program FieldedCheckerboardStep Bool Step B :=
  let marks := foldedWhiteStepSlotsProgram
  let tail := (projectSecond N (prodBitEncoding N (prodBitEncoding N B))).comp marks
  let exit := (projectSecond N (prodBitEncoding N B)).comp tail
  (projectSecond N B).comp exit

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram foldedWhiteStepSlotsProgram

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

end SymPlGH.Record
