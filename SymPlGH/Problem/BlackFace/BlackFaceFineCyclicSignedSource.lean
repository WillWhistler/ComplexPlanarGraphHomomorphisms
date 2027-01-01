module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSignedArms
public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicUnitSource

/-!
# Public checkerboard query with literal signed arms

The fixed degree-two identity on either shore reads the inverse
square-class vector of the represented work state. The decoder
retains its field scale together with the two class-fibre sizes.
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

variable (conj : H.field.K →+* H.field.K)
    (leftChart : FieldReaderClassChart conj (leftSquareRows H) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows H) q)
    (leftVectorScale rightVectorScale : P.field.K)
    (LeftLive : leftVectorScale ≠ 0) (RightLive : rightVectorScale ≠ 0)
    (leftPhase : ∀ x, leftWork.phase ⟨.inl x,rfl⟩ = embed (fieldReaderPhase conj (leftSquareRows H) q x))
    (rightPhase : ∀ y, rightWork.phase ⟨.inr y,rfl⟩ = embed (fieldReaderPhase conj (rightSquareRows H) q y))
    (leftVector : ∀ a x, leftWork.workAt ⟨.inl a,rfl⟩ 0 one[.inl x] =
      if fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a then
        leftVectorScale * (embed (fieldReaderPhase conj (leftSquareRows H) q x))⁻¹ else 0)
    (rightVector : ∀ b y, rightWork.workAt ⟨.inr b,rfl⟩ 0 one[.inr y] =
      if fieldReaderClass (rightSquareRows H) y = fieldReaderClass (rightSquareRows H) b then
        rightVectorScale * (embed (fieldReaderPhase conj (rightSquareRows H) q y))⁻¹ else 0)
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)

private abbrev valueBits := valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.Record
