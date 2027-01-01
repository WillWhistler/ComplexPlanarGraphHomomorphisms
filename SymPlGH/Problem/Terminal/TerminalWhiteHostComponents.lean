module

public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay

/-!
# Read the two rooted contours of the terminal host

The last printed row reads the protected base and the retired tip
in their original numbering. The root and host lookups use those
addresses in the current recipe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

private abbrev N := natBitEncoding
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Selected := prodBitEncoding Step N
private abbrev Recipe := checkerboardReplayEntranceBits
private abbrev Port := physicalRootPortBits
private abbrev Root := listBitEncoding Port
private abbrev Roots := listBitEncoding Root
private abbrev Signed := listBitEncoding checkerboardSocketPairBits
private abbrev Slot := sumBitEncoding checkerboardSocketPairBits N
private abbrev Host := listBitEncoding Slot
private abbrev Hosts := listBitEncoding Host
private abbrev Words := SymPlGH.NativeOwner.addressedWordBits

/-- The components of the terminal white host: its two root contours and its degree-two slots. -/
abbrev TerminalWhiteHostComponents := (List DecoratedRootSlot × List DecoratedRootSlot) × List DegreeTwoHostSlot

attribute [local irreducible] foldedWhiteStepSlotsProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
