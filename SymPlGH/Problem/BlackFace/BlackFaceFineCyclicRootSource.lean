module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicRightRootMenu
public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicSignedSource

/-!
# Public checkerboard evaluation with both finite root menus

Each source root and head is constructed on its physical shore.
The splitters are supplied at their finite ordered work states.
The same public decoder reads all resulting root and split scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    {left_grade right_grade : R.PortCurrent}
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K) (edgeLive : edgeScalar ≠ 0)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (inhabited : 0 < q)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ x, H.field.complexEmbedding (conj x) = star (H.field.complexEmbedding x))
    (leftChart : FieldReaderClassChart conj (leftSquareRows H) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows H) q)

theorem BlackFaceFineCyclicRootSource.positive_of_period {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega
open BlackFaceFineCyclicRootSource

variable
    (leftSplits : (k : Fin period) → CheckerboardSiteSplit (R := R) false left_grade k.val)
    (rightSplits : (k : Fin period) → CheckerboardSiteSplit (R := R) true right_grade k.val)
    (leftScale rightScale : Fin period → P.field.K)
    (LeftLive : ∀ k, leftScale k ≠ 0) (RightLive : ∀ k, rightScale k ≠ 0)
    (leftRead : ∀ k x, (leftSplits k).act (checkerboardWorkState
      (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicLeftRootWork period embed conj x) (k.val+1)) x.val) =
      leftScale k • appendState
        (checkerboardWorkState
          (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicLeftRootWork period embed conj x) 0) x.val)
        (checkerboardWorkState (cyclicLeftRootWork period embed conj x k) x.val))
    (rightRead : ∀ k x, (rightSplits k).act (checkerboardWorkState
      (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicRightRootWork period embed conj x) (k.val+1)) x.val) =
      rightScale k • appendState
        (checkerboardWorkState
          (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicRightRootWork period embed conj x) 0) x.val)
        (checkerboardWorkState (cyclicRightRootWork period embed conj x k) x.val))

private abbrev valueBits := valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.Record
