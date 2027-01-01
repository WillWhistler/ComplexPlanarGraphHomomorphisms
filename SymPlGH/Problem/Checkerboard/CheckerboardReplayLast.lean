module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayProgram

/-!
# Finish the costed checkerboard replay at the closed petal

The incoming recipes and branch equations cover the earlier clocks.
The final state comes from the printed terminal fold and carries its
literal paid receipt.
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
local notation "Result" => optionBitEncoding (checkerboardReplayStateBits G k)

private abbrev Input (D : FramedProductData P R) := FieldedNonzeroConnectedInput D.residuePalette
private abbrev InputBits (D : FramedProductData P R) := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev source (D : FramedProductData P R) (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph
private abbrev trace (D : FramedProductData P R) (x : Input D) :=
  (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  checkerboardReplayNumberedBranch checkerboardReplayNumberedMoveProgram checkerboardReplayClosedFoldReadProgram
  initialCheckerboardReplayState framedCheckerboardReplayProgram

end SymPlGH.Record
