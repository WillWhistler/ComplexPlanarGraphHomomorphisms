module

public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveShifts
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalTransport

/-!
# Framing with actual shift generators

A normalized effective shift supplies the original mark word,
the actual pendant, and the common scalar needed by the framed
substitution. Exact roots of both shift generators in the working
field suffice for framing. The residue-one case uses the normalized
generators themselves as gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R}

/-- Read the actual product of a normalized left generator as a
framed shift. -/
def LeftFramedPendantShift.ofNormalized
    (S : NormalizedEffectiveShift R false (D.leftFramedOrder : ZMod R.leftOrder))
    (root : ∀ x, D.leftGauge x ^ D.leftFramedOrder = S.table ⟨.inl x,rfl⟩) :
    LeftFramedPendantShift D where
  pendant := S.product.pendant.gadget
  unmarked := S.product.pendant.unmarked
  marks := S.product.marks
  grade := by
    have grade : (((S.product.marks.map R.left_grade).sum : ℕ) : ZMod R.leftOrder) -
        (S.product.pendant.degree : ZMod R.leftOrder) = D.leftFramedOrder := S.residue
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      (by simpa only [Nat.cast_add,UnmarkedUnary.degree] using sub_eq_iff_eq_add.mp grade)
  scalar := S.product.value S.base
  scalar_ne_zero := S.nonzero S.base
  read := by
    intro x
    rw [root x,← shoreWordValue_left (P := P) S.product.marks x]
    exact S.value_eq_scale_mul ⟨.inl x,rfl⟩

/-- Read the actual product of a normalized right generator as a
framed shift. -/
def RightFramedPendantShift.ofNormalized
    (S : NormalizedEffectiveShift R true (D.rightFramedOrder : ZMod R.rightOrder))
    (root : ∀ y, D.rightGauge y ^ D.rightFramedOrder = S.table ⟨.inr y,rfl⟩) :
    RightFramedPendantShift D where
  pendant := S.product.pendant.gadget
  unmarked := S.product.pendant.unmarked
  marks := S.product.marks
  grade := by
    have grade : (((S.product.marks.map R.right_grade).sum : ℕ) : ZMod R.rightOrder) -
        (S.product.pendant.degree : ZMod R.rightOrder) = D.rightFramedOrder := S.residue
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      (by simpa only [Nat.cast_add,UnmarkedUnary.degree] using sub_eq_iff_eq_add.mp grade)
  scalar := S.product.value S.base
  scalar_ne_zero := S.nonzero S.base
  read := by
    intro y
    rw [root y,← shoreWordValue_right (P := P) S.product.marks y]
    exact S.value_eq_scale_mul ⟨.inr y,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Construct the framed presentation, including counterparts for
both actual shift resources, using exact roots in the working field. -/
theorem exists_actualFraming_of_normalizedShifts
    (leftRootOrder : ℕ) (leftRootPositive : 0 < leftRootOrder)
    (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ leftRootOrder = 1)
    (rightRootOrder : ℕ) (rightRootPositive : 0 < rightRootOrder)
    (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ rightRootOrder = 1)
    {a b : ℕ} (aPositive : 0 < a) (aDivides : a ∣ R.leftOrder)
    (bPositive : 0 < b) (bDivides : b ∣ R.rightOrder)
    (left : NormalizedEffectiveShift R false (a : ZMod R.leftOrder))
    (right : NormalizedEffectiveShift R true (b : ZMod R.rightOrder))
    (leftGauge : Fin l → P.field.K) (rightGauge : Fin r → P.field.K)
    (leftPowers : ∀ x, leftGauge x ^ a = left.table ⟨.inl x,rfl⟩)
    (rightPowers : ∀ y, rightGauge y ^ b = right.table ⟨.inr y,rfl⟩) :
    ∃ D : FramedProductData P R,
      D.leftFramedOrder = a ∧ D.rightFramedOrder = b ∧
      D.leftGauge = leftGauge ∧ D.rightGauge = rightGauge ∧
      Nonempty (LeftFramedPendantShift D) ∧ Nonempty (RightFramedPendantShift D) := by
  have leftFinite x : IsOfFinOrder (leftGauge x) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨a * left.order,Nat.mul_pos aPositive left.positive,?_⟩
    rw [pow_mul,leftPowers]
    exact left.periodic ⟨.inl x,rfl⟩
  have rightFinite y : IsOfFinOrder (rightGauge y) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨b * right.order,Nat.mul_pos bPositive right.positive,?_⟩
    rw [pow_mul,rightPowers]
    exact right.periodic ⟨.inr y,rfl⟩
  let D := FramedProductData.ofFiniteOrder P R leftRootOrder leftRootPositive leftRoots
    rightRootOrder rightRootPositive rightRoots leftGauge leftFinite rightGauge rightFinite
    a aPositive aDivides b bPositive bDivides
  exact ⟨D,rfl,rfl,rfl,rfl,⟨LeftFramedPendantShift.ofNormalized left leftPowers⟩,
    ⟨RightFramedPendantShift.ofNormalized right rightPowers⟩⟩

end SymPlGH.TwoSorted
