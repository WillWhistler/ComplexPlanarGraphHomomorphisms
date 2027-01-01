module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap
public import SymPlGH.Problem.BlackFace.BlackFaceFinePointWeights

/-!
# The two identity leaves of a cyclic left site

The positive and negative orientations of the signed equality path
carry the row and column charges of the host inclusion. Their input
charges cancel at the neutral COPY centre. The normalized reads are
both coordinate columns, and the native head pays both path scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {q : ℕ} {H P : Presentation q q} {R : ResiduePalette P} {grade : R.PortCurrent}
    (D : CheckerboardSiteCouponMenu R false false grade 1)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable
    (arm : MarkedRectangularOperator R one[false] one[false] one[grade] one[grade])
    (unit : MarkedRectangularOperator R one[false] one[false] one[0] one[0])
    (unitScale : P.field.K)
    (unitRead : ∀ x z : Fin q ⊕ Fin q,
      unit.table one[x] one[z] = if z = x ∧ shoreSide x = false then unitScale else 0)
    (head : D.head = nativeCheckerboardSiteHead arm unit (signedLeftPath R period positive rightPeriod leftPeriod)
      (negativeSignedLeftPath R period positive rightPeriod leftPeriod))
    (phase : Colour q q false → P.field.K) (work : Colour q q false → ℕ → PortState P 1)
    (rootScale splitScale : ℕ → P.field.K)
    (rootRead : ∀ n x pins, (D.rootAt n).table pins one[x.val] =
      (rootScale n * phase x ^ (n+1)) * checkerboardWorkState (work x n) x.val pins)
    (stepRead : ∀ k x, (D.splitAt k).act (checkerboardWorkState (work x (k+1)) x.val) =
      splitScale k • appendState (checkerboardWorkState (work x 0) x.val)
        (checkerboardWorkState (work x k) x.val))

local notation "PositivePath" => signedLeftPath R period positive rightPeriod leftPeriod
local notation "NegativePath" => negativeSignedLeftPath R period positive rightPeriod leftPeriod
local notation "PathScale" => checkerboardCyclicFaceCapScale (P := P) period edgeScalar

include leftPeriod rightPeriod block torsion hadamard unitRead head in
/-- Read the literal left head on its selected work vector.
The supplied neutral equality unit keeps the original fine colour. -/
def cyclicLeftFineSiteRead : FineSiteRead D where
  phase := phase
  work := work
  arm x signed := arm.act (work x 0) one[signed]
  primal x row := if row = x.val then 1 else 0
  dual x col := if col = x.val then 1 else 0
  rootScale := rootScale
  splitScale := splitScale
  headScale := unitScale * PathScale ^ 2
  rootRead := rootRead
  stepRead := stepRead
  headRead x signed row col := by
    have connector := cyclicParallelPath_eq_scaledEquality period positive embed edgeScalar block torsion hadamard
    let s : P.field.K := (q : P.field.K) * edgeScalar ^ period
    have factor : (q : P.field.K) * s = PathScale := by
      unfold s checkerboardCyclicFaceCapScale
      rw [pow_two, mul_assoc]
    have primal := signedLeftPath_table R period positive rightPeriod leftPeriod s connector x.val row
    have dual := negativeSignedLeftPath_table R period positive rightPeriod leftPeriod s connector x.val col
    simp only [x.property, eq_self, and_true, factor] at primal dual
    rw [head, act_nativeCheckerboardSiteHead arm unit PositivePath NegativePath unitScale unitRead
      (work x 0) x.val signed row col x.property, primal, dual]
    by_cases sameRow : row = x.val <;> by_cases sameCol : col = x.val <;>
      simp [sameRow,sameCol,pow_two,mul_assoc,mul_left_comm,mul_comm]

local notation "Read" => cyclicLeftFineSiteRead D period positive leftPeriod rightPeriod embed edgeScalar
  block torsion hadamard arm unit unitScale unitRead head phase work rootScale splitScale rootRead stepRead

end SymPlGH.Record.CheckerboardSiteCoupon
