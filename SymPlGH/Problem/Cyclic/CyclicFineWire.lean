module

public import SymPlGH.Problem.BlackFace.BlackFacePoweredLeftWire
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Fine-colour through-wires at a cyclic degree

The signed equality path has current one. Its positive parallel
copies realize any requested degree. At degree zero a whole period
keeps the fine-colour equality and closes its current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  (period : ℕ) (positive : 0 < period)
  (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Colour" => (Fin q ⊕ Fin q)

/-- Use actual positive powers even at the neutral cut. -/
def cyclicWireCopies (period grade : ℕ) : ℕ :=
  if grade = 0 then period else grade

include positive in
/-- The cyclic wire copies is positive. -/
theorem cyclicWireCopies_pos (grade : ℕ) : 0 < cyclicWireCopies period grade := by
  by_cases zero : grade = 0 <;> simp [cyclicWireCopies,zero,positive,Nat.pos_of_ne_zero]

include leftPeriod rightPeriod in
private theorem totalCurrent_zero : (period : R.PortCurrent) = 0 := by
  apply Prod.ext
  · change (period : ZMod R.leftOrder) = 0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr leftPeriod
  · change (period : ZMod R.rightOrder) = 0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr rightPeriod

include leftPeriod rightPeriod in
/-- The cyclic wire copies of `grade` carry the current `grade`. -/
theorem cyclicWireCopies_current (grade : ℕ) :
    (cyclicWireCopies period grade : R.PortCurrent) = (grade : R.PortCurrent) := by
  by_cases zero : grade = 0
  · simp only [cyclicWireCopies,zero,ite_true,Nat.cast_zero]
    exact totalCurrent_zero R period leftPeriod rightPeriod
  · simp only [cyclicWireCopies,ite_eq_right zero]

/-- On the exact same ordered left cut use the actual power of the
signed equality wire. -/
def cyclicLeftFineWire (grade : ℕ) :
    MarkedRectangularOperator R one[false] one[false] one[(grade : R.PortCurrent)] one[(grade : R.PortCurrent)] := by
  let k := cyclicWireCopies period grade
  let A := (signedLeftPath R period positive rightPeriod leftPeriod).checkerboardPoweredLeftWire (k-1)
  have count : checkerboardWorkCurrent (1 : R.PortCurrent) (k-1) = (grade : R.PortCurrent) := by
    rw [checkerboardWorkCurrent_eq,Nat.sub_add_cancel (cyclicWireCopies_pos period positive grade),
      nsmul_one,cyclicWireCopies_current R period leftPeriod rightPeriod]
  exact A.castWordsAndCurrents rfl rfl (congrArg (fun a _ => a) count) (congrArg (fun a _ => a) count)

/-- Use the same construction with the two shores exchanged. -/
def cyclicRightFineWire (grade : ℕ) :
    MarkedRectangularOperator R one[true] one[true] one[(grade : R.PortCurrent)] one[(grade : R.PortCurrent)] := by
  let A := (cyclicLeftFineWire R.transpose period positive rightPeriod leftPeriod grade).swapShores
  have charge : (Prod.swap ∘ one[(grade : R.transpose.PortCurrent)]) = one[(grade : R.PortCurrent)] := by
    funext i
    rfl
  exact A.castWordsAndCurrents rfl rfl charge charge

variable {H : Presentation q q} (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
  (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
  (periodic : ∀ x y, H.block x y ^ period = 1)
  (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

/-- Each retained copy pays the original signed-path scale. -/
def cyclicFineWireScale (grade : ℕ) : P.field.K :=
  checkerboardCyclicFaceCapScale (P := P) period edgeScalar ^ cyclicWireCopies period grade

/-- The fine-wire scale is nonzero for an inhabited palette with nonzero edge scalar. -/
theorem cyclicFineWireScale_ne_zero (qPositive : 0 < q) (live : edgeScalar ≠ 0) (grade : ℕ) :
    cyclicFineWireScale (P := P) period edgeScalar grade ≠ 0 :=
  pow_ne_zero _ (checkerboardCyclicFaceCapScale_ne_zero (P := P) period edgeScalar qPositive live)

include block periodic hadamard in
/-- The left fine-colour through-wire has value the fine-wire scale at `(x, x)` for `x` on the left
    shore, and zero elsewhere. -/
theorem cyclicLeftFineWire_table (grade : ℕ) (y x : Colour) :
    (cyclicLeftFineWire R period positive leftPeriod rightPeriod grade).table one[y] one[x] =
      if y = x ∧ shoreSide x = false then cyclicFineWireScale (P := P) period edgeScalar grade else 0 := by
  rw [cyclicLeftFineWire,table_castWordsAndCurrents,checkerboardPoweredLeftWire_table,
    Nat.sub_add_cancel (cyclicWireCopies_pos period positive grade)]
  have path := cyclicParallelPath_eq_scaledEquality period positive embed edgeScalar block periodic hadamard
  rw [signedLeftPath_table R period positive rightPeriod leftPeriod _ path]
  by_cases read : y = x ∧ shoreSide x = false
  · simp only [ite_eq_left read,cyclicFineWireScale,checkerboardCyclicFaceCapScale]
    congr 1
    rw [pow_two,mul_assoc]
  · simp [read,zero_pow (cyclicWireCopies_pos period positive grade).ne']

set_option backward.isDefEq.respectTransparency false in
include block periodic hadamard in
/-- The cyclic right fine wire is diagonal on the right shore with the fine wire scale of the
    grade, and `0` elsewhere. -/
theorem cyclicRightFineWire_table (grade : ℕ) (y x : Colour) :
    (cyclicRightFineWire R period positive leftPeriod rightPeriod grade).table one[y] one[x] =
      if y = x ∧ shoreSide x = true then cyclicFineWireScale (P := P) period edgeScalar grade else 0 := by
  rw [cyclicRightFineWire,table_castWordsAndCurrents]
  let A := cyclicLeftFineWire R.transpose period positive rightPeriod leftPeriod grade
  have read := A.table_swapShores one[y.swap] one[x.swap]
  simp only [Function.comp_def,Sum.swap_swap] at read
  change A.swapShores.table one[y] one[x] = _
  rw [read,cyclicLeftFineWire_table (H := H.transpose) (P := P.transpose)
    R.transpose period positive rightPeriod leftPeriod embed edgeScalar
    (fun x y => block y x) (fun x y => periodic y x) hadamard.transpose]
  change (if y.swap = x.swap ∧ shoreSide x.swap = false
    then cyclicFineWireScale (P := P) period edgeScalar grade else 0) = _
  rcases x with x | x <;> rcases y with y | y <;> simp [shoreSide]

end SymPlGH.TwoSorted
