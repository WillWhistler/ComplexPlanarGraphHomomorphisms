module

public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicCapSource
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeftSite
public import SymPlGH.Problem.BlackFace.BlackFaceFiniteCyclicSiteReads

/-!
# Public checkerboard query from a finite cyclic site menu

The physical equality paths supply the two left identity leaves.
Each site's root and splitter are read from the finite residue menu.
The same decoder computes the corresponding exact scale products.
-/

@[expose] public section

noncomputable section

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
    (leftUnit : MarkedRectangularOperator R one[false] one[false] one[0] one[0])
    (leftUnitScale : P.field.K) (leftUnitLive : leftUnitScale ≠ 0)
    (leftUnitRead : ∀ x z : Fin q ⊕ Fin q, leftUnit.table one[x] one[z] =
      if z = x ∧ shoreSide x = false then leftUnitScale else 0)
    (leftHead : left.head = nativeCheckerboardSiteHead leftArm leftUnit
      (signedLeftPath R period positive rightPeriod leftPeriod)
      (negativeSignedLeftPath R period positive rightPeriod leftPeriod))
    (rightArm : MarkedRectangularOperator R one[true] one[true] one[right_grade] one[right_grade])
    (rightUnit : MarkedRectangularOperator R one[true] one[true] one[0] one[0])
    (rightUnitScale : P.field.K) (rightUnitLive : rightUnitScale ≠ 0)
    (rightUnitRead : ∀ x z : Fin q ⊕ Fin q, rightUnit.table one[x] one[z] =
      if z = x ∧ shoreSide x = true then rightUnitScale else 0)
    (rightHead : right.head = nativeCheckerboardSiteHead rightArm rightUnit (checkerboardCyclicPrimal R)
      (checkerboardCyclicDual R period positive leftPeriod rightPeriod))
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
