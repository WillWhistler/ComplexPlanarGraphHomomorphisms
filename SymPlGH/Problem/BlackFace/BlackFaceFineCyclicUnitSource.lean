module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicNeutralUnits
public import SymPlGH.Problem.BlackFace.BlackFaceFiniteCyclicSource

/-!
# Checkerboard site menus with constructed neutral units

The supplied finite roots and splits keep their original physical
words. A head on each shore is assembled using the scaled Hadamard
identity and its two matrix leaves.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {grade leaf : R.PortCurrent}

/-- Use a different final head on the same finite root and split menu. -/
def replaceHead (D : CheckerboardSiteCouponMenu R side false grade leaf)
    (head : CheckerboardSiteHead (R := R) side false grade leaf) :
    CheckerboardSiteCouponMenu R side false grade leaf :=
  {D with head := head}

end SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

namespace SymPlGH.Record.CheckerboardSiteCoupon.CyclicSiteWorkRead

open SymPlGH.TwoSorted MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {grade leaf : R.PortCurrent}
    {D : CheckerboardSiteCouponMenu R side false grade leaf}

/-- The finite work certificate uses the same actual roots and splits. -/
def replaceHead (C : CyclicSiteWorkRead D) (head : CheckerboardSiteHead (R := R) side false grade leaf) :
    CyclicSiteWorkRead (D.replaceHead head) where
  phase := C.phase
  work := C.work
  rootScale := C.rootScale
  splitScale := C.splitScale
  phasePeriod := C.phasePeriod
  rootLive := C.rootLive
  splitLive := C.splitLive
  root := C.root
  split := C.split

end SymPlGH.Record.CheckerboardSiteCoupon.CyclicSiteWorkRead

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} {H P : Presentation q q} {R : ResiduePalette P}
    {left_grade right_grade : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade 1}
    {right : CheckerboardSiteCouponMenu R true false right_grade 1}
    (leftWork : CyclicSiteWorkRead left) (rightWork : CyclicSiteWorkRead right)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K) (edgeLive : edgeScalar ≠ 0)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (inhabited : 0 < q)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable
    (leftArm : MarkedRectangularOperator R one[false] one[false] one[left_grade] one[left_grade])
    (rightArm : MarkedRectangularOperator R one[true] one[true] one[right_grade] one[right_grade])
    (conj : H.field.K →+* H.field.K)
    (leftChart : FieldReaderClassChart conj (leftSquareRows H) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows H) q)
    (leftScale rightScale : P.field.K)
    (LeftLive : leftScale ≠ 0) (RightLive : rightScale ≠ 0)
    (leftPhase : ∀ x, leftWork.phase ⟨.inl x,rfl⟩ = embed (fieldReaderPhase conj (leftSquareRows H) q x))
    (rightPhase : ∀ y, rightWork.phase ⟨.inr y,rfl⟩ = embed (fieldReaderPhase conj (rightSquareRows H) q y))
    (leftArmRead : ∀ a x, leftArm.act (leftWork.workAt ⟨.inl a,rfl⟩ 0) one[.inl x] =
      if fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a
      then leftScale * embed (conj (fieldReaderPhase conj (leftSquareRows H) q x)) else 0)
    (rightArmRead : ∀ y b, rightArm.act (rightWork.workAt ⟨.inr b,rfl⟩ 0) one[.inr y] =
      if fieldReaderClass (rightSquareRows H) y = fieldReaderClass (rightSquareRows H) b
      then rightScale * embed (conj (fieldReaderPhase conj (rightSquareRows H) q y)) else 0)
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)

private abbrev valueBits := valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.Record
