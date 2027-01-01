module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicNeutralUnits
public import SymPlGH.Problem.BlackFace.BlackFaceSquareCharts
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint

/-!
# The signed degree-two arms of the checkerboard site

Two copies of the negative signed equality path give the prescribed
current on both ends. Their scaled identity acts on the represented
inverse square-class vector at the last work position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted MarkedRectangularOperator ResidueBoundaryGadget
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent}
    (perLeft : shoreComponent R false grade = -2) (perRight : shoreComponent R true grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Path" => negativeSignedLeftPath R period positive rightPeriod leftPeriod

theorem BlackFaceCyclicSignedArms.leftContour_at (i : Fin 2) : operatorContour one[false] one[false] i = false := by
  fin_cases i <;> rfl
open BlackFaceCyclicSignedArms

include perLeft in
/-- The two literal paths retain the original ordered left cut. -/
def checkerboardCyclicSignedLeftArm :
    MarkedRectangularOperator R one[false] one[false] one[grade] one[grade] where
  gadget := (Path).gadget.joinParallel (Path).gadget
  entry i := by
    have old : ((Path).gadget.portCurrent (Fin.castAdd 1 i.rev)).1 + (-1) = 0 := (Path).entry i
    have exactGrade : grade.1 = -2 := perLeft
    change (((Path).gadget.joinParallel (Path).gadget).portCurrent (Fin.castAdd 1 i.rev)).1 + grade.1 = 0
    rw [joinParallel_leftCurrent _ _ _ (leftContour_at _),exactGrade]
    linear_combination 2 * old
  exit i := by
    have old : ((Path).gadget.portCurrent (Fin.natAdd 1 i)).1 - (-1) = 0 := (Path).exit i
    have exactGrade : grade.1 = -2 := perLeft
    change (((Path).gadget.joinParallel (Path).gadget).portCurrent (Fin.natAdd 1 i)).1 - grade.1 = 0
    rw [joinParallel_leftCurrent _ _ _ (leftContour_at _),exactGrade]
    linear_combination 2 * old

/-- The right arm has the same contour after exchanging the shores. -/
def checkerboardCyclicSignedRightArm :
    MarkedRectangularOperator R one[true] one[true] one[grade] one[grade] :=
  (checkerboardCyclicSignedLeftArm R.transpose period positive rightPeriod leftPeriod (grade := grade.swap)
    perRight).swapShores

include block torsion hadamard in
/-- The signed left arm has value the cyclic neutral unit scale at `(x, x)` for `x` on the left
    shore, and zero elsewhere. -/
theorem checkerboardCyclicSignedLeftArm_table (x z : Fin q ⊕ Fin q) :
    (checkerboardCyclicSignedLeftArm R period positive leftPeriod rightPeriod perLeft).table one[x] one[z] =
      if z = x ∧ shoreSide x = false then checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar else 0 := by
  let scale := (q : P.field.K) * edgeScalar^period
  have connector := cyclicParallelPath_eq_scaledEquality period positive embed edgeScalar block torsion hadamard
  have edgeScale : (q : P.field.K)*scale = checkerboardCyclicFaceCapScale (P := P) period edgeScalar := by
    unfold scale checkerboardCyclicFaceCapScale
    rw [pow_two,mul_assoc]
  have read := negativeSignedLeftPath_table R period positive rightPeriod leftPeriod scale connector z x
  change ((Path).gadget.joinParallel (Path).gadget).tensor (operatorContour one[z] one[x]) = _
  rw [joinParallel_tensor]
  change (Path).table one[x] one[z] * (Path).table one[x] one[z] = _
  rw [read,edgeScale]
  by_cases same : z = x
  · subst z
    by_cases typed : shoreSide x = false <;> simp [typed,checkerboardCyclicNeutralUnitScale,pow_two]
  · simp [same,Ne.symm same]

section Action

variable {R} {side : Bool} (arm : MarkedRectangularOperator R one[side] one[side] one[grade] one[grade])
    (scale : P.field.K)
    (diagonal : ∀ x z : Fin q ⊕ Fin q, arm.table one[x] one[z] = if z = x ∧ shoreSide x = side then scale else 0)

variable {conj : H.field.K →+* H.field.K} {rows : Fin q → Fin q → H.field.K}
    (chart : FieldReaderClassChart conj rows q)
    (colour : Fin q → Fin q ⊕ Fin q) (onShore : ∀ x, shoreSide (colour x) = side)
    (source : Fin q → PortState P 1) (vectorScale : P.field.K)
    (workRead : ∀ a x, source a one[colour x] =
      if fieldReaderClass rows x = fieldReaderClass rows a then
        vectorScale * (embed (fieldReaderPhase conj rows q x))⁻¹ else 0)

end Action
end SymPlGH.Record
