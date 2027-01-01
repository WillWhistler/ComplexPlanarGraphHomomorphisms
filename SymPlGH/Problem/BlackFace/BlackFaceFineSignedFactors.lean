module

public import SymPlGH.Problem.BlackFace.BlackFaceFineSiteFactors
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSignedCoupon
/-!
# Contract the physical signed kernels across both fine endpoints

Each supported arm is an inverse-phase class vector. Its pairing
with the actual signed coupon produces the class kernel and
keeps both fibre sizes and all fixed scalar factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped BigOperators Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu R true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))

local notation "one[" a "]" => (fun _ : Fin 1 => a)

/-- Fixed table relations for the actual arms and signed coupon. -/
structure CheckerboardSignedClassRead where
  leftSize : ℕ
  rightSize : ℕ
  leftOf : Fin l → Fin leftSize
  rightOf : Fin r → Fin rightSize
  leftCount : ℕ
  rightCount : ℕ
  left_width : ∀ i, (Finset.univ.filter fun x => leftOf x = i).card = leftCount
  right_width : ∀ j, (Finset.univ.filter fun y => rightOf y = j).card = rightCount
  LeftLive : ∀ x, checkerboardFineLeftPhase leftRead x ≠ 0
  RightLive : ∀ y, checkerboardFineRightPhase rightRead y ≠ 0
  leftScale : P.field.K
  rightScale : P.field.K
  edgeScale : P.field.K
  core : Matrix (Fin leftSize) (Fin rightSize) P.field.K
  leftArmRead : ∀ a x, checkerboardFineLeftArm leftRead a x =
    if leftOf x = leftOf a then leftScale * (checkerboardFineLeftPhase leftRead x)⁻¹ else 0
  rightArmRead : ∀ y b, checkerboardFineRightArm rightRead y b =
    if rightOf y = rightOf b then rightScale * (checkerboardFineRightPhase rightRead y)⁻¹ else 0
  edgeRead : ∀ x y, edge.table one[.inl x] one[.inr y] =
    edgeScale * checkerboardFineLeftPhase leftRead x * checkerboardFineRightPhase rightRead y *
      core (leftOf x) (rightOf y)

variable {leftRead rightRead edge} (C : CheckerboardSignedClassRead leftRead rightRead edge)

/-- The signed kernel at a pair of colours: the core at their classes. -/
def CheckerboardSignedClassRead.kernel (x : Fin l) (y : Fin r) : P.field.K :=
  C.core (C.leftOf x) (C.rightOf y)

/-- The scale of the signed class read. -/
def CheckerboardSignedClassRead.scale : P.field.K :=
  ((C.leftCount : P.field.K) * C.leftScale) * ((C.rightCount : P.field.K) * C.rightScale) * C.edgeScale

/-- At fixed original colours, the pair of physical signed
wires gives the corresponding class entry with its scale. -/
theorem CheckerboardSignedClassRead.contract (a : Fin l) (b : Fin r) :
    (∑ x : Fin l, ∑ y : Fin r, checkerboardFineLeftArm leftRead a x *
      edge.table one[.inl x] one[.inr y] * checkerboardFineRightArm rightRead y b) =
      C.scale * C.kernel a b := by
  let phaseL := checkerboardFineLeftPhase leftRead
  let phaseR := checkerboardFineRightPhase rightRead
  let leftTable : Matrix (Fin C.leftSize) (Fin l) P.field.K :=
    fun i x => if C.leftOf x = i then C.leftScale * (phaseL x)⁻¹ else 0
  let rightTable : Matrix (Fin r) (Fin C.rightSize) P.field.K :=
    fun y j => if C.rightOf y = j then C.rightScale * (phaseR y)⁻¹ else 0
  let middle : Matrix (Fin l) (Fin r) P.field.K := fun x y => edge.table one[.inl x] one[.inr y]
  let i := C.leftOf a
  let j := C.rightOf b
  let kernel : Matrix (Fin C.leftSize) (Fin C.rightSize) P.field.K := C.edgeScale • C.core
  have middleRead (x y) : middle x y = phaseL x * phaseR y * kernel (C.leftOf x) (C.rightOf y) := by
    change edge.table one[.inl x] one[.inr y] = _
    rw [C.edgeRead]
    simp only [kernel,Matrix.smul_apply,smul_eq_mul,phaseL,phaseR]
    ac_rfl
  have comparison := checkerboard_signed_compression C.leftOf C.rightOf C.leftCount C.rightCount C.left_width C.right_width
    phaseL phaseR C.leftScale C.rightScale C.LeftLive C.RightLive leftTable middle rightTable kernel
    (fun _ _ => rfl) middleRead (fun _ _ => rfl)
  have entry := congrFun (congrFun comparison i) j
  calc
    _ = ∑ x : Fin l, ∑ y : Fin r, leftTable i x * middle x y * rightTable y j := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [C.leftArmRead,C.rightArmRead]
    _ = ∑ y : Fin r, ∑ x : Fin l, leftTable i x * middle x y * rightTable y j := Finset.sum_comm
    _ = (leftTable * middle * rightTable) i j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.mul_apply,Finset.sum_mul]
    _ = _ := entry.trans (by
      simp only [CheckerboardSignedClassRead.scale,CheckerboardSignedClassRead.kernel,kernel,Matrix.smul_apply,smul_eq_mul]
      ac_rfl)

variable (input : SeededCheckerboardInput P)
abbrev BlackFaceFineSignedFactors.graph := input.source.graph
open BlackFaceFineSignedFactors
private abbrev Neg := PublicNegativeEdge (graph input) input.success

attribute [local irreducible] computedPublicNegativeEdge numberedCheckerboardProgram
  publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

variable (sigma : PublicBlockAssignment (graph input) l r)

private theorem sameEnumeration {A : Type} (one two : Fintype A) :
    @Finset.univ A one = @Finset.univ A two := by
  ext a
  exact iff_of_true (@Finset.mem_univ A one a) (@Finset.mem_univ A two a)

end SymPlGH.Record
