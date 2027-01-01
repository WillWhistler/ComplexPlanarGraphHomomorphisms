module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivRootRowsProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawCodeProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# A total source-paid printer for the two-class graph

The physical packet contains the two fixed-root lists and the two
per-variable root-label rows. Even and odd numeric tags keep the two
shores distinct. The compact-origin graph printer ranks
tagged labels and emits a checked binary graph code. For malformed
packets it remains total, filling a short second label row with zero
and discarding edges whose endpoints are absent.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixTwoEquivRawPacketProgram := natBitEncoding
abbrev L_graphMatrixTwoEquivRawPacketProgram := listBitEncoding N_graphMatrixTwoEquivRawPacketProgram
abbrev GraphMatrixTwoEquivRawPacketProgram.Pair := prodBitEncoding L_graphMatrixTwoEquivRawPacketProgram L_graphMatrixTwoEquivRawPacketProgram
open GraphMatrixTwoEquivRawPacketProgram
abbrev GraphMatrixTwoEquivRawPacketProgram.Packet := prodBitEncoding Pair Pair
abbrev GraphMatrixTwoEquivRawPacketProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixTwoEquivRawPacketProgram.RawEdges := listBitEncoding C

/-- Encode a left root or label as an even numeric origin. -/
noncomputable def leftClassTagProgram : Program ℕ ℕ N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram :=
  add.comp ((Program.identity N_graphMatrixTwoEquivRawPacketProgram).fanout (Program.identity N_graphMatrixTwoEquivRawPacketProgram))

/-- A left class is tagged with an even number. -/
@[simp] theorem leftClassTagProgram_run (x : ℕ) :
    leftClassTagProgram.run x = x + x := rfl

/-- Encode a right root or label as an odd numeric origin. -/
noncomputable def rightClassTagProgram : Program ℕ ℕ N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram :=
  addOne.comp ((Program.identity N_graphMatrixTwoEquivRawPacketProgram).fanout (Program.identity N_graphMatrixTwoEquivRawPacketProgram))

/-- A right class is tagged with an odd number. -/
@[simp] theorem rightClassTagProgram_run (x : ℕ) :
    rightClassTagProgram.run x = x + x + 1 := rfl

/-- One paired variable-label row becomes a raw edge occurrence. -/
noncomputable def taggedClassEdgeProgram :
    Program (ℕ × ℕ) RawConstraint
      (prodBitEncoding N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram) C := by
  let I := prodBitEncoding N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram
  let first : Program (ℕ × ℕ) ℕ I N_graphMatrixTwoEquivRawPacketProgram := projectFirst N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram
  let second : Program (ℕ × ℕ) ℕ I N_graphMatrixTwoEquivRawPacketProgram := projectSecond N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram
  let scope := listFixedPrograms I N_graphMatrixTwoEquivRawPacketProgram
    [leftClassTagProgram.comp first,
      rightClassTagProgram.comp second]
  let zero := constant I N_graphMatrixTwoEquivRawPacketProgram 0
  let fields := zero.fanout scope
  let edge : ℕ × ℕ → RawConstraint := fun pair =>
    { label := 0,
      scope := [pair.1 + pair.1,
        pair.2 + pair.2 + 1] }
  refine {
    run := edge
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro pair
      change (prodBitEncoding N_graphMatrixTwoEquivRawPacketProgram L_graphMatrixTwoEquivRawPacketProgram).encode
          (fields.run pair) = C.encode (edge pair)
      simp [fields, scope, zero, first, second, edge]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.polytime)
    · intro _; rfl
    · intro pair
      change (prodBitEncoding N_graphMatrixTwoEquivRawPacketProgram L_graphMatrixTwoEquivRawPacketProgram).encode
          (fields.run pair) = C.encode (edge pair)
      simp [fields, scope, zero, first, second, edge]
      rfl

/-- A class edge joins the even tag of the left class to the odd tag of the right class. -/
@[simp] theorem taggedClassEdgeProgram_run (x y : ℕ) :
    taggedClassEdgeProgram.run (x, y) =
      ({ label := 0,
         scope := [x + x, y + y + 1] } : RawConstraint) := rfl

/-- The two root lists print one origin list, with left roots first
and right roots second. -/
noncomputable def taggedClassOriginsProgram :
    Program (List ℕ × List ℕ) (List ℕ) Pair L_graphMatrixTwoEquivRawPacketProgram :=
  (appendFramedList N_graphMatrixTwoEquivRawPacketProgram).comp
    (((mapFramedList leftClassTagProgram).comp
      (projectFirst L_graphMatrixTwoEquivRawPacketProgram L_graphMatrixTwoEquivRawPacketProgram)).fanout
      ((mapFramedList rightClassTagProgram).comp
        (projectSecond L_graphMatrixTwoEquivRawPacketProgram L_graphMatrixTwoEquivRawPacketProgram)))

/-- The tagged origins program returns `2x` for each `x` in `left` followed by `2y + 1` for each
    `y` in `right`. -/
@[simp] theorem taggedClassOriginsProgram_run
    (left right : List ℕ) :
    taggedClassOriginsProgram.run (left, right) =
      left.map (fun x => x + x) ++
        right.map (fun x => x + x + 1) := rfl

/-- Zip the two full root-label rows, then print one tagged raw edge
for every left-row frame. The second row defaults to zero if short. -/
noncomputable def taggedClassEdgesProgram :
    Program (List ℕ × List ℕ) (List RawConstraint)
      Pair RawEdges :=
  (mapFramedList taggedClassEdgeProgram).comp
    (zipFramedListsWithDefault N_graphMatrixTwoEquivRawPacketProgram N_graphMatrixTwoEquivRawPacketProgram 0)

/-- The tagged edges program sends the `i`-th pair `(x, y)` of `left` and `right` (with `y`
    defaulting to `0`) to a constraint with label `0` and scope `[2x, 2y + 1]`. -/
@[simp] theorem taggedClassEdgesProgram_run
    (left right : List ℕ) :
    taggedClassEdgesProgram.run (left, right) =
      (left.mapIdx fun index first =>
        (first, right[index]?.getD 0)).map fun pair =>
          { label := 0,
            scope := [pair.1 + pair.1,
              pair.2 + pair.2 + 1] } := rfl

/-- Source-paid raw graph-code printer from the four physical rows. -/
noncomputable def twoEquivRawPacketProgram :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      RawInstance Packet RawInstance.complexityBitEncoding := by
  let roots : Program _ (List ℕ × List ℕ) Packet Pair :=
    projectFirst Pair Pair
  let labels : Program _ (List ℕ × List ℕ) Packet Pair :=
    projectSecond Pair Pair
  let origins := taggedClassOriginsProgram.comp roots
  let edges := taggedClassEdgesProgram.comp labels
  exact rawCompactCodeProgram.comp (origins.fanout edges)

/-- The raw packet program builds the compact code of the tagged class origins of the roots and the
    tagged class edges of the labels. -/
@[simp] theorem twoEquivRawPacketProgram_run
    (roots labels : List ℕ × List ℕ) :
    twoEquivRawPacketProgram.run (roots, labels) =
      rawCompactCode
        (taggedClassOriginsProgram.run roots)
        (taggedClassEdgesProgram.run labels) := rfl

end SymPlGH.Problem.GraphMatrix
