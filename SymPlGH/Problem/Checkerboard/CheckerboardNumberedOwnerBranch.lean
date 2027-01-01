module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOwnerClient
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayProgram

/-!
# The numbered checkerboard branches with retained owner recipes
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2200

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.UnitEquation
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} {Owners : Type}
  (ownerBits : BitEncoding Owners)

local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Pair" => prodBitEncoding (State) ownerBits
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (Pair) fieldedCheckerboardStepBits
local notation "Result" => optionBitEncoding (State)

/-- Execute the numbered core branch on the core of the same entering cut. -/
def checkerboardLiftOwnerBranch
    (core : CheckerboardReplayCutProgram G k) : Program Move (Option Core) (MoveBits) (Result) :=
  core.comp (((projectFirst (State) ownerBits).comp
    (projectFirst (Pair) fieldedCheckerboardStepBits)).fanout
      (projectSecond (Pair) fieldedCheckerboardStepBits))

variable (left right : ScalarLedger G k) (menu : List (NativePassageFactors (ScalarLedger G k)))
  (turn : ScalarLedger G k →* ScalarLedger G k)
  (whiteBigon openFold : Program ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) ownerBits) fieldedCheckerboardStepBits)
    (optionBitEncoding (checkerboardReplayStateBits G k)))

local notation "Writer" => Program (Core × Move) (Option Owners)
  (prodBitEncoding (State) (MoveBits)) (optionBitEncoding ownerBits)

/-- Use the original numbered M2 and black moves. The white
moves take their measured arguments from the entering owner state. -/
def checkerboardNumberedOwnerBranch : Fin 5 → Program Move (Option Core) (MoveBits) (Result)
  | ⟨0,_⟩ => checkerboardLiftOwnerBranch ownerBits (checkerboardDegreeTwoReplayProgram turn left right menu)
  | ⟨1,_⟩ => checkerboardLiftOwnerBranch ownerBits (checkerboardReplayBlackBigonProgram left right menu turn)
  | ⟨2,_⟩ => checkerboardLiftOwnerBranch ownerBits (checkerboardReplayBlackLeafProgram left right menu turn)
  | ⟨3,_⟩ => whiteBigon
  | ⟨4,_⟩ =>
      let terminal := foldedWhiteTerminalBitProgram.comp (projectSecond (Pair) fieldedCheckerboardStepBits)
      let close := checkerboardLiftOwnerBranch ownerBits (checkerboardReplayClosedFoldProgram (G := G) (k := k))
      (selectByBool (Result)).comp (terminal.fanout (close.fanout openFold))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev source (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap
  checkerboardReplayClosedFoldProgram checkerboardReplayClosedFoldReadProgram checkerboardNumberedOwnerBranch

end SymPlGH.Record
