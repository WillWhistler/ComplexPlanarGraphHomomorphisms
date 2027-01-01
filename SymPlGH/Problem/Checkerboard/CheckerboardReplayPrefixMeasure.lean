module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayProgram

/-!
# Count the seed and additive growth along the numbered trace

A uniform charge per original row gives a polynomial bound for
the accumulated count. Each charge uses the original input size.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
variable {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "State" => CheckerboardReplayState G k
local notation "Move" => CheckerboardReplayCutProgram G k
local notation "Reply" => optionBitEncoding (checkerboardReplayStateBits G k)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev InBits := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev src (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardReplayNumberedMoveProgram checkerboardReplayNumberedBranch

end SymPlGH.Record
