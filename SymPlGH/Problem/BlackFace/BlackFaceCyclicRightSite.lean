module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeaf
public import SymPlGH.Problem.BlackFace.BlackFaceFinePointWeights

/-!
# A cyclic right site with its literal matrix leaf

The physical head joins one source edge and its complementary
bundle to the neutral fine colour. The semantic dual uses the
reciprocal interaction. Its fixed scalar is retained once per
head in the exact site-scale ledger.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {grade : R.PortCurrent}
    (D : CheckerboardSiteCouponMenu R true false grade 1)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (edgeScalar : P.field.K) (edgeLive : edgeScalar ≠ 0)
    (arm : MarkedRectangularOperator R one[true] one[true] one[grade] one[grade])
    (unit : MarkedRectangularOperator R one[true] one[true] one[0] one[0])
    (unitScale : P.field.K)
    (unitRead : ∀ x z : Fin l ⊕ Fin r, unit.table one[x] one[z] = if z = x ∧ shoreSide x = true then unitScale else 0)
    (head : D.head = nativeCheckerboardSiteHead arm unit (checkerboardCyclicPrimal R)
      (checkerboardCyclicDual R period positive leftPeriod rightPeriod))
    (phase : Colour l r true → P.field.K) (work : Colour l r true → ℕ → PortState P 1)
    (rootScale splitScale : ℕ → P.field.K)
    (rootRead : ∀ n x pins, (D.rootAt n).table pins one[x.val] =
      (rootScale n * phase x ^ (n+1)) * checkerboardWorkState (work x n) x.val pins)
    (stepRead : ∀ k x, (D.splitAt k).act (checkerboardWorkState (work x (k+1)) x.val) =
      splitScale k • appendState (checkerboardWorkState (work x 0) x.val)
        (checkerboardWorkState (work x k) x.val))

theorem leaf_normalize {K : Type*} [Field K] (a c p d s : K) (live : s ≠ 0) :
    a * (c * (p * d)) = (c * s) * (a * (p * (s⁻¹ * d))) := by
  field_simp [live]

include edgeLive unitRead head in
/-- Use the two literal cyclic arms in the chosen head. Its
recorded scalar includes the dual bundle's whole-period factor. -/
def cyclicRightFineSiteRead : FineSiteRead D where
  phase := phase
  work := work
  arm x signed := arm.act (work x 0) one[signed]
  primal x row := (checkerboardCyclicPrimal R).table one[row] one[x.val]
  dual x col := (edgeScalar ^ period)⁻¹ *
    (checkerboardCyclicDual R period positive leftPeriod rightPeriod).table one[col] one[x.val]
  rootScale := rootScale
  splitScale := splitScale
  headScale := unitScale * edgeScalar ^ period
  rootRead := rootRead
  stepRead := stepRead
  headRead x signed row col := by
    rw [head]
    rw [act_nativeCheckerboardSiteHead arm unit (checkerboardCyclicPrimal R)
      (checkerboardCyclicDual R period positive leftPeriod rightPeriod) unitScale unitRead
        (work x 0) x.val signed row col x.property]
    exact leaf_normalize _ _ _ _ _ (pow_ne_zero _ edgeLive)

local notation "Read" => cyclicRightFineSiteRead D period positive leftPeriod rightPeriod edgeScalar edgeLive
  arm unit unitScale unitRead head phase work rootScale splitScale rootRead stepRead

end SymPlGH.Record.CheckerboardSiteCoupon
