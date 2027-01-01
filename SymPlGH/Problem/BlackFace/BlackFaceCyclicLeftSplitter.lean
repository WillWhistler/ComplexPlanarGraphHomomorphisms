module

public import SymPlGH.Problem.BlackFace.BlackFaceSplitWithCopyAction
public import SymPlGH.Problem.BlackFace.BlackFacePoweredSquareRoot

/-!
# The literal left splitter on inverse square-class work states

The incoming work and fine colour meet at the same COPY centre.
The two outgoing stars have counts one and the remaining arm
count. Their input phases cancel the selected inverse phase.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perLeft : shoreComponent R false grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (leftSquareRows H) q)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- A period of at least two is positive. -/
theorem cyclicLeftSplitter_period_pos {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega

local notation "Star" => checkerboardCyclicSquareStar R period wide leftPeriod rightPeriod perLeft
local notation "Pass" => checkerboardCyclicSignedLeftArm R period (cyclicLeftSplitter_period_pos wide) leftPeriod rightPeriod perLeft
local notation "Unit" => checkerboardCyclicNeutralLeftUnit R period (cyclicLeftSplitter_period_pos wide) leftPeriod rightPeriod
local notation "WireScale" => checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar
local notation "StarScale" => checkerboardCyclicFaceCapScale (P := P) period edgeScalar

/-- The actual ordered splitter leaves the two class coordinates
independent and keeps both adjacent fine-colour outputs. -/
def checkerboardCyclicLeftSplitter (n : ℕ) : CheckerboardSiteSplit (R := R) false grade n :=
  checkerboardSplitWithCopy Unit (turnCheckerboardWire (checkerboardPoweredLeftWire Pass (n+1))) Star
    (checkerboardPoweredLeftWire Star n)

/-- Count three neutral wires, the retained charged wire, and the
two outgoing class stars. -/
def checkerboardCyclicSplitterScale (n : ℕ) : P.field.K :=
  (WireScale^3 * WireScale^(n+2)) * StarScale^(n+2)

end SymPlGH.Record
