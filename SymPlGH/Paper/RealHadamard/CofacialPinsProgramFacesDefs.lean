module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramEval

/-!
# The numeric data of the evaluation with pins on several faces

With `k` specified faces, a pin carries the state `s = c + 64 j`: the colour
`c < 64` of the one-face evaluation in its low six bits and its face `j < k`.
The pins are grouped by face, shore and prescribed label. A sector prescribes, for
every group, the total of the neighbour sums over its pins; its label system is
the one-face label system together with one row per group and bit, the sum of
the adjacency rows of the group's pins. The evaluation sums the values of the
`4^(8k)` sector systems, with the shore, twin and `4`-per-free-vertex factors of
the colours.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The value of a label system with given rows. -/
noncomputable def rowsSystemValue (n : ℕ) (edges : List (ℕ × ℕ)) (pinBits : List (Bool × Bool))
    (rows : List BoolParityRow) : ℤ :=
  match boolBasisAddRows (List.replicate (2 * n) none) rows with
  | none => 0
  | some basis =>
      let coset := booleanCosetOfBasis basis
      let phaseTable := cofacialPhaseTable n edges pinBits coset.1 coset.2
      (if phaseTable.1 then -1 else 1) * (booleanFullPhaseGaussianPair phaseTable.2).1


/-- The pins with their faces forgotten: the colour `s mod 64` of each state. -/
def colourPins (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) := pins.map fun pin => (pin.1, pin.2 % 64)

/-- The group keys of `k` faces: a face, a shore and a prescribed label. -/
def groupKeys (k : ℕ) : List (ℕ × Bool × (Bool × Bool)) :=
  (List.range k).flatMap fun j => [false, true].flatMap fun b =>
    [(false, false), (false, true), (true, false), (true, true)].map fun l => (j, b, l)

/-- A state belongs to a group. -/
def stateInGroup (key : ℕ × Bool × (Bool × Bool)) (s : ℕ) : Bool :=
  decide (s / 64 = key.1) && (s.testBit 5 == key.2.1) && (s.testBit 2 == key.2.2.1) &&
    (s.testBit 1 == key.2.2.2)

/-- An adjacency row placed in the block of bit `c` of a word of length `2n`. -/
def blockRow (n : ℕ) (c : Bool) (row : List Bool) : List Bool :=
  if c then List.replicate n false ++ row else row ++ List.replicate n false

/-- The row of a group and bit: the sum of the block adjacency rows of the group's
pins, with the prescribed target. -/
def groupRow (n : ℕ) (adjacency : List (List Bool)) (table : List (Option ℕ))
    (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) : BoolParityRow :=
  (((List.range n).filter fun v => match table.getD v none with
      | none => false
      | some s => stateInGroup key s).foldl
    (fun acc v => boolRowXor acc (blockRow n c (adjacency.getD v [])))
        (List.replicate (2 * n) false),
    target)

/-- The group rows of a sector, given as the list of its group totals in the order
of `groupKeys`. -/
def groupRows (k n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ))
    (sector : List (Bool × Bool)) : List BoolParityRow :=
  ((groupKeys k).zip sector).flatMap fun entry =>
    [groupRow n (adjacencyRows n edges) table entry.1 false entry.2.1,
      groupRow n (adjacencyRows n edges) table entry.1 true entry.2.2]

/-- All sectors of `k` faces: every list of `8k` group totals. -/
def sectorList : ℕ → List (List (Bool × Bool))
  | 0 => [[]]
  | m + 1 => (sectorList m).flatMap fun rest =>
      [(false, false), (false, true), (true, false), (true, true)].map fun t => t :: rest

/-- The value of one sector system. -/
noncomputable def sectorSystemValue (k n : ℕ) (edges pins : List (ℕ × ℕ))
    (sector : List (Bool × Bool)) : ℤ :=
  rowsSystemValue n edges (pinFrequencyBits (pinTable n (colourPins pins)))
    (labelRows n edges (pinTable n (colourPins pins)) ++ groupRows k n edges
        (pinTable n pins) sector)

/-- The evaluator with `k` faces on numeric data. -/
noncomputable def facesEvaluateNumeric (k n : ℕ) (edges pins : List (ℕ × ℕ)) : ℤ :=
  (shoreSolutionCount n edges (colourPins pins) : ℤ) *
    twinFactorValue n edges (pinTable n (colourPins pins)) *
      4 ^ freeVertexCount (pinTable n (colourPins pins)) *
        ((sectorList (8 * k)).map (sectorSystemValue k n edges pins)).sum

end SymPlGH.Paper.RealHadamard
