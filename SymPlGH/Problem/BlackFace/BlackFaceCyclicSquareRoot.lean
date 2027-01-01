module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSquareStar
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSignedArms
public import SymPlGH.Problem.BlackFace.BlackFaceRootWithCopy
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# The physical square-class root with one remaining arm

The ordered star contributes the square class vector. A turned
charged equality wire retains the original input and the neutral
identity supplies its fine-colour copy on the adjacent output.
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

private theorem period_positive {n : ℕ} (large : 2 ≤ n) : 0 < n := by omega

local notation "Keep" => turnCheckerboardWire (checkerboardCyclicSignedLeftArm R period (period_positive wide)
  leftPeriod rightPeriod perLeft)
local notation "Arm" => checkerboardCyclicSquareStar R period wide leftPeriod rightPeriod perLeft
local notation "Unit" => checkerboardCyclicNeutralLeftUnit R period (period_positive wide) leftPeriod rightPeriod
local notation "WireScale" => checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar
local notation "StarScale" => checkerboardCyclicFaceCapScale (P := P) period edgeScalar

/-- The inverse-phase class vector represented on the physical left
shore. Its normalization is fixed here to the unscaled class column. -/
def checkerboardLeftInverseSquareVector (a : Fin q) : PortState P 1 := fun pins =>
  match pins 0 with
  | .inl x => if fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a then
      (embed (fieldReaderPhase conj (leftSquareRows H) q x))⁻¹ else 0
  | .inr _ => 0

end SymPlGH.Record
