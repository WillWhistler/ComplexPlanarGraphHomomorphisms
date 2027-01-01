module

public import SymPlGH.Problem.Original.OriginalBlackHostReplay
public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafSelection

/-!
# Retire the selected black host and emit its fringe replay

The retiring tip's old black socket opens the host word. The
replay tape swaps only adjacent fringes of opposite shores.
The other old host words retain their exact positions and visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

private abbrev N := natBitEncoding
private abbrev Slot := sumBitEncoding checkerboardSocketPairBits N
private abbrev Word := listBitEncoding Slot
private abbrev Words := listBitEncoding Word
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Anchor := prodBitEncoding Step N
private abbrev Tags := listBitEncoding boolBitEncoding

attribute [local irreducible] blackLeafStepRootsProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
