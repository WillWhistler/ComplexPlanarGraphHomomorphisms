module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.Native.NativeNeutralIdentity
public import SymPlGH.Problem.Marked.MarkedShoreSwap

/-!
# Neutral equality units in the normalized cyclic palette

Gluing the two signed paths on their ordered ends cancels their
currents and multiplies their equality scales. The same construction
on the transposed interaction gives the right unit after exchanging
its two shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted ResidueBoundaryGadget MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Pos" => signedLeftPath R period positive rightPeriod leftPeriod
local notation "Neg" => negativeSignedLeftPath R period positive rightPeriod leftPeriod

theorem BlackFaceCyclicNeutralUnits.leftContour_at (i : Fin 2) : operatorContour one[false] one[false] i = false := by
  fin_cases i <;> rfl
open BlackFaceCyclicNeutralUnits

/-- Place the two opposite signed paths on one ordered binary cut. -/
def checkerboardCyclicNeutralLeftUnit :
    MarkedRectangularOperator R one[false] one[false] one[0] one[0] where
  gadget := (Pos).gadget.joinParallel (Neg).gadget
  entry i := by
    have a : ((Pos).gadget.portCurrent (Fin.castAdd 1 i.rev)).1 + 1 = 0 := (Pos).entry i
    have b : ((Neg).gadget.portCurrent (Fin.castAdd 1 i.rev)).1 + (-1) = 0 := (Neg).entry i
    change (((Pos).gadget.joinParallel (Neg).gadget).portCurrent (Fin.castAdd 1 i.rev)).1 + 0 = 0
    rw [add_zero,joinParallel_leftCurrent _ _ _ (leftContour_at _)]
    linear_combination a + b
  exit i := by
    have a : ((Pos).gadget.portCurrent (Fin.natAdd 1 i)).1 - 1 = 0 := (Pos).exit i
    have b : ((Neg).gadget.portCurrent (Fin.natAdd 1 i)).1 - (-1) = 0 := (Neg).exit i
    change (((Pos).gadget.joinParallel (Neg).gadget).portCurrent (Fin.natAdd 1 i)).1 - 0 = 0
    rw [sub_zero,joinParallel_leftCurrent _ _ _ (leftContour_at _)]
    linear_combination a + b

/-- Exchange the two shores of the same neutral path construction. -/
def checkerboardCyclicNeutralRightUnit :
    MarkedRectangularOperator R one[true] one[true] one[0] one[0] :=
  (checkerboardCyclicNeutralLeftUnit R.transpose period positive rightPeriod leftPeriod).swapShores

/-- Both signed paths contribute their exact equality scales. -/
def checkerboardCyclicNeutralUnitScale : P.field.K :=
  (checkerboardCyclicFaceCapScale (P := P) period edgeScalar)^2

include block torsion hadamard in
/-- The unit on the left is the scaled identity on its full
physical shore, with all other pins giving zero. -/
theorem checkerboardCyclicNeutralLeftUnit_table (x z : Fin q ⊕ Fin q) :
    (checkerboardCyclicNeutralLeftUnit R period positive leftPeriod rightPeriod).table one[x] one[z] =
      if z = x ∧ shoreSide x = false then checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar else 0 := by
  let s := (q : P.field.K) * edgeScalar^period
  have connector := cyclicParallelPath_eq_scaledEquality period positive embed edgeScalar block torsion hadamard
  have scale : (q : P.field.K)*s = checkerboardCyclicFaceCapScale (P := P) period edgeScalar := by
    unfold s checkerboardCyclicFaceCapScale
    rw [pow_two,mul_assoc]
  have forward := signedLeftPath_table R period positive rightPeriod leftPeriod s connector z x
  have backward := negativeSignedLeftPath_table R period positive rightPeriod leftPeriod s connector z x
  change ((Pos).gadget.joinParallel (Neg).gadget).tensor (operatorContour one[z] one[x]) = _
  rw [joinParallel_tensor]
  change (Pos).table one[x] one[z] * (Neg).table one[x] one[z] = _
  rw [forward,backward,scale]
  by_cases same : z = x
  · subst z
    by_cases typed : shoreSide x = false <;> simp [typed,checkerboardCyclicNeutralUnitScale,pow_two]
  · simp [same,Ne.symm same]

include block torsion hadamard in
/-- On the right, the unit reads inverse column orthogonality
via the unchanged ordered table of the transposed path. -/
theorem checkerboardCyclicNeutralRightUnit_table (x z : Fin q ⊕ Fin q) :
    (checkerboardCyclicNeutralRightUnit R period positive leftPeriod rightPeriod).table one[x] one[z] =
      if z = x ∧ shoreSide x = true then checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar else 0 := by
  let path := checkerboardCyclicNeutralLeftUnit R.transpose period positive rightPeriod leftPeriod
  have swap := path.table_swapShores one[x.swap] one[z.swap]
  simp only [Function.comp_def,Sum.swap_swap] at swap
  change path.swapShores.table one[x] one[z] = _
  rw [swap]
  have transposeBlock (a b : Fin q) : P.transpose.block a b = edgeScalar * embed (H.transpose.block a b) := block b a
  have transposeTorsion (a b : Fin q) : H.transpose.block a b ^ period = 1 := torsion b a
  have transposeHadamard : Matrix.IsHadamard (fun a b => H.transpose.field.complexEmbedding (H.transpose.block a b)) :=
    hadamard.transpose
  have read := checkerboardCyclicNeutralLeftUnit_table (H := H.transpose) (P := P.transpose)
    R.transpose period positive rightPeriod leftPeriod embed edgeScalar transposeBlock transposeTorsion transposeHadamard
    x.swap z.swap
  rw [show path.table one[x.swap] one[z.swap] = _ from read]
  change (if z.swap = x.swap ∧ shoreSide x.swap = false then
    checkerboardCyclicNeutralUnitScale (P := P) period edgeScalar else 0) = _
  rcases x with x | x <;> rcases z with z | z <;> simp [shoreSide]

end SymPlGH.Record
