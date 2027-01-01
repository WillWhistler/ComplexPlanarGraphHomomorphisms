module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicSource

/-!
# Checkerboard evaluation with the literal cyclic face cap

The public query prints the signed-left path at each face join.
The recovery program accounts for its exact fixed scalar in
both the ordered face products and the trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} {H P : Presentation q q} {R : ResiduePalette P}
    {left_grade right_grade : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade 1}
    {right : CheckerboardSiteCouponMenu R true false right_grade 1}
    (leftRead : FineSiteRead left)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K) (edgeLive : edgeScalar ≠ 0)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (inhabited : 0 < q)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable
    (arm : MarkedRectangularOperator R one[true] one[true] one[right_grade] one[right_grade])
    (unit : MarkedRectangularOperator R one[true] one[true] one[0] one[0])
    (unitScale : P.field.K)
    (unitRead : ∀ x z : Fin q ⊕ Fin q, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = true then unitScale else 0)
    (head : right.head = nativeCheckerboardSiteHead arm unit (checkerboardCyclicPrimal R)
      (checkerboardCyclicDual R period positive leftPeriod rightPeriod))
    (phase : Colour q q true → P.field.K) (work : Colour q q true → ℕ → PortState P 1)
    (rootScale splitScale : ℕ → P.field.K)
    (rootRead : ∀ n x pins, (right.rootAt n).table pins one[x.val] =
      (rootScale n * phase x ^ (n+1)) * checkerboardWorkState (work x n) x.val pins)
    (stepRead : ∀ k x, (right.splitAt k).act (checkerboardWorkState (work x (k+1)) x.val) =
      splitScale k • appendState (checkerboardWorkState (work x 0) x.val)
        (checkerboardWorkState (work x k) x.val))

variable
    (conj : H.field.K →+* H.field.K)
    (leftChart : FieldReaderClassChart conj (leftSquareRows H) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows H) q)
    (leftScale rightScale : P.field.K)
    (leftPhase : ∀ x, checkerboardFineLeftPhase leftRead x = embed (fieldReaderPhase conj (leftSquareRows H) q x))
    (rightPhase : ∀ y, phase ⟨.inr y,rfl⟩ = embed (fieldReaderPhase conj (rightSquareRows H) q y))
    (leftArm : ∀ a x, checkerboardFineLeftArm leftRead a x =
      if fieldReaderClass (leftSquareRows H) x = fieldReaderClass (leftSquareRows H) a
      then leftScale * embed (conj (fieldReaderPhase conj (leftSquareRows H) q x)) else 0)
    (rightArm : ∀ y b, arm.act (work ⟨.inr b,rfl⟩ 0) (fun _ => .inr y) =
      if fieldReaderClass (rightSquareRows H) y = fieldReaderClass (rightSquareRows H) b
      then rightScale * embed (conj (fieldReaderPhase conj (rightSquareRows H) q y)) else 0)
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (leftPrimal : ∀ x y : Fin q, leftRead.primal ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftDual : ∀ x y : Fin q, leftRead.dual ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftMenu rightMenu : CheckerboardLocalScaleMenu P.field.toValueCodecPresentation)
    (leftScales : CheckerboardFineScalePrograms leftRead leftMenu)
    (rightRoot : ∀ n word, rightMenu.root.run (n+1,word) = rootScale n)
    (rightNullary : ∀ word, rightMenu.root.run (0,word) = 1)
    (rightSplit : ∀ n, rightMenu.split.run n = splitScale n)
    (siteLive : ∀ (input : EvenCheckerboardInput R) v, checkerboardFineSiteScalar leftRead
      (cyclicRightFineSiteRead right period positive leftPeriod rightPeriod edgeScalar edgeLive
        arm unit unitScale unitRead head phase work rootScale splitScale rootRead stepRead) input.val v ≠ 0)
    (LeftLive : leftScale ≠ 0) (RightLive : rightScale ≠ 0)

private abbrev valueBits := valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.Record
