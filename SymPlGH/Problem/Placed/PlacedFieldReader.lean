module

public import SymPlGH.Problem.Field.FieldReaderCycleCurrent
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# The mixed reader as a placed map

Rotate the same cut to start at the right control. The two neutral
left ports form its output interval. All pins and the field
insertion remain unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical

/-- The shore of the control pin: right. -/
abbrev rightControl : Fin 1 → Bool := fun _ => true
/-- The shores of the two output pins: left. -/
abbrev leftOutputs : Fin 2 → Bool := fun _ => false

/-- The control pin of the reader, at the right vertex `y`. -/
def controlPins {l r : ℕ} (y : Fin r) : Fin 1 → Fin l ⊕ Fin r := fun _ => .inr y

/-- The cyclic rotation places the second left output first on the
output interval. -/
def outputPins {l r : ℕ} (x z : Fin l) : Fin 2 → Fin l ⊕ Fin r :=
  ![.inl z,.inl x]

theorem PlacedFieldReader.rotatedWord :
    word ∘ (finAddFlip : Fin (1+2) ≃ Fin (2+1)).symm = operatorContour rightControl leftOutputs := by
  funext i
  fin_cases i <;> rfl
open PlacedFieldReader

variable {q period : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  (a b : Fin period) (positive : 0 < period)
  (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (mark : Fin P.rightFields.length)
  (grade : fieldDegree a b % period ≡ R.right_grade mark [MOD R.rightOrder])

/-- The incoming current is opposite to the exposed control tag. -/
def inputCurrent : Fin 1 → R.PortCurrent :=
  fun _ => (0, -(controlDegree a b : ZMod R.rightOrder))

def PlacedFieldReader.readerContour : ResidueBoundaryGadget R (operatorContour rightControl leftOutputs) :=
  rotatedWord ▸ ((taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides).rotateMarkedBoundary
    (a := 1) (b := 2)

theorem readerContour_current (i : Fin 3) :
    (readerContour R a b positive leftDivides rightDivides mark grade).portCurrent i =
      ((taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides).portCurrent
        ((finAddFlip : Fin (1+2) ≃ Fin (2+1)).symm i) := by
  rw [readerContour,castMarkedWord_current,rotateMarkedBoundary_current]

set_option backward.isDefEq.respectTransparency false in
/-- A literal plane reader with one incoming charged right line and
two outgoing neutral left lines. -/
def placedReader : MarkedRectangularOperator R rightControl leftOutputs
    (inputCurrent R a b) (fun _ => 0) where
  gadget := readerContour R a b positive leftDivides rightDivides mark grade
  entry j := by
    rw [readerContour_current]
    have zero : j = 0 := Subsingleton.elim _ _
    subst j
    let G := (taggedGadget R a b positive mark grade).toLocal leftDivides rightDivides
    have noMark : G.input.rightMarks (1 : Fin 2) = [] := by
      rw [show G.input.rightMarks (1 : Fin 2) =
        ((taggedGadget R a b positive mark grade).right (1 : Fin 2)).map Prod.fst from rfl,
        taggedGadget_rightMarks]
      rfl
    change ((bundlePlane a b).val.rightDegree (1 : Fin 2) : ZMod R.rightOrder) -
      ((G.input.rightMarks (1 : Fin 2)).map R.right_grade).sum +
      -(controlDegree a b : ZMod R.rightOrder) = 0
    rw [bundleRightDegree_control,noMark]
    simp
  exit j := by
    rw [readerContour_current,sub_zero]
    have castPeriod : (period : ZMod R.leftOrder) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr leftDivides
    have neutral (x : Fin 2) :
        ((bundlePlane a b).val.leftDegree x : ZMod R.leftOrder) = 0 := by
      rw [bundle_left_degree,Nat.cast_mul,castPeriod,mul_zero]
    simp only [leftOutputs,ResiduePalette.CurrentNeutral,Bool.false_eq_true,ite_false]
    have positions : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases positions j with rfl | rfl
    · rw [show (finAddFlip : Fin (1+2) ≃ Fin (2+1)).symm (Fin.natAdd 1 (0 : Fin 2)) =
        (2 : Fin 3) by decide]
      change ((bundlePlane a b).val.leftDegree (1 : Fin 2) : ZMod R.leftOrder) - ((0 : ℕ) : ZMod R.leftOrder) = 0
      rw [neutral,Nat.cast_zero,sub_zero]
    · rw [show (finAddFlip : Fin (1+2) ≃ Fin (2+1)).symm (Fin.natAdd 1 (1 : Fin 2)) =
        (0 : Fin 3) by decide]
      change ((bundlePlane a b).val.leftDegree (0 : Fin 2) : ZMod R.leftOrder) - ((0 : ℕ) : ZMod R.leftOrder) = 0
      rw [neutral,Nat.cast_zero,sub_zero]

/-- With periodic block entries and a compatible conjugation, the placed field reader has table at
    output pins `(x, z)` and control pin `y` equal to `q` times the field current of the block
    powers `a`, `b` and the right field at `(y, x, z)`. -/
theorem placedReader_table_eq_current
    (order : 0 < q) (periodic : ∀ x y, P.block x y ^ period = 1)
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (y x z : Fin q) :
    let A : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i j => P.block i j ^ a.val
    let B : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun i j => P.block i j ^ b.val
    (placedReader R a b positive leftDivides rightDivides mark grade).table (outputPins x z) (controlPins y) =
      (q : P.field.K) * fieldCurrent conj A B (P.rightFields.get mark) y x z := by
  change (readerContour R a b positive leftDivides rightDivides mark grade).tensor
    (operatorContour (controlPins y) (outputPins x z)) = _
  unfold readerContour
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor]
  have pinRead : operatorContour (controlPins y) (outputPins x z) ∘
      (finAddFlip : Fin (1+2) ≃ Fin (2+1)) = pins y x z := by
    funext i
    fin_cases i <;> rfl
  rw [pinRead]
  exact taggedGadget_tensor_eq_current R a b positive order leftDivides rightDivides
    mark grade periodic embed conj compatible y x z

end SymPlGH.TwoSorted.FieldReaderCycle
