module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayLast

/-!
# Extend the prefix allowance through the last fold

The last row is paid by the encoding bound of the original trace.
The closed client then bounds its own output using the size of
that row and of the entering recipe. The same enlarged cap covers
the earlier prefixes and the terminal state.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "State" => CheckerboardReplayState G k
local notation "Move" => CheckerboardReplayCutProgram G k
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Result" => optionBitEncoding StateBits

private abbrev Input (D : FramedProductData P R) := FieldedNonzeroConnectedInput D.residuePalette
private abbrev InputBits (D : FramedProductData P R) := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev source (D : FramedProductData P R) (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (D : FramedProductData P R) (x : Input D) :=
  (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardReplayClosedFoldProgram checkerboardReplayClosedFoldReadProgram checkerboardReplayNumberedBranch
  initialCheckerboardReplayState framedCheckerboardReplayProgram

end SymPlGH.Record
