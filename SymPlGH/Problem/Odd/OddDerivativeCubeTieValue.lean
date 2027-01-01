module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantMarked

/-!
# The doubled neutral retained-colour tie

The CRT bundle and its complement give a phase-weighted Gram path.
The mirrored path cancels both gauge factors and leaves exactly the
scaled indicator of equality of the retained colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH.TwoSorted.ProductPendant
open scoped Classical BigOperators

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The physical representative of the CRT projection power. -/
def tieCount : ℕ := D.period.power % D.period.fullPeriod

/-- The tie count is less than the full period. -/
theorem tieCount_lt : D.tieCount < D.period.fullPeriod := Nat.mod_lt _ D.period.fullPeriod_pos

private theorem complement_pow_eq_inv {K : Type*} [Field K] {z : K} {period count : ℕ}
    (positive : 0 < period) (bounds : count ≤ period) (roots : z ^ period = 1) :
    z ^ (period-count) = (z^count)⁻¹ := by
  have live : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow positive.ne'] at roots
    exact zero_ne_one roots
  exact ((mul_eq_one_iff_inv_eq₀ (pow_ne_zero count live)).mp (by
    rw [← pow_add,Nat.add_sub_of_le bounds,roots])).symm

private theorem onePath_read
    (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1) (side : Bool) (i j : Fin q) :
    bundledPathTable (shoreBlock P.block side) D.tieCount (D.period.fullPeriod-D.tieCount) i j =
      bundledPathTable (shoreBlock (fun x y => P.block x y ^ D.period.power) side)
        1 (D.period.twoPeriod-1) i j := by
  let source := shoreBlock P.block side
  let powered := shoreBlock (fun x y => P.block x y ^ D.period.power) side
  let H := D.powered.onShore side
  have roots (x y : Fin q) : source x y ^ D.period.fullPeriod = 1 := by
    cases side <;> exact root _ _
  have power (x y : Fin q) : source x y ^ D.tieCount = powered x y := by
    have same := pow_eq_pow_of_modEq (Nat.mod_modEq D.period.power D.period.fullPeriod) (roots x y)
    cases side <;> exact same
  have poweredRoot (x y : Fin q) : powered x y ^ D.period.twoPeriod = 1 := by
    have read := H.read x y
    change powered x y = _ at read
    rw [read]
    simp only [mul_pow,H.leftRoot,H.rightRoot,H.coreRoot,mul_one]
  unfold bundledPathTable
  apply Finset.sum_congr rfl
  intro v _
  change source i v ^ D.tieCount * source j v ^ (D.period.fullPeriod-D.tieCount) =
    powered i v ^ 1 * powered j v ^ (D.period.twoPeriod-1)
  rw [complement_pow_eq_inv D.period.fullPeriod_pos D.tieCount_lt.le (roots j v),power,power,
    complement_pow_eq_inv D.period.twoPeriod_pos D.period.twoPeriod_pos (poweredRoot j v)]
  simp only [pow_one]

/-- Each endpoint gains one full period. The product of the two
summed centres depends only on equality of the retained colour. -/
theorem doubledTie_read
    (root : ∀ i j, P.block i j ^ D.period.fullPeriod = 1) (side : Bool) (i j : Fin q) :
    bundledPathTable (shoreBlock P.block side) D.tieCount (D.period.fullPeriod-D.tieCount) i j *
      bundledPathTable (shoreBlock P.block side) D.tieCount (D.period.fullPeriod-D.tieCount) j i =
      scaledEqualityConnector ((q : P.field.K)^2) (D.retained side i) (D.retained side j) := by
  let H := D.powered.onShore side
  rw [D.onePath_read root side i j,D.onePath_read root side j i,
    H.firstPath D.period.twoPeriod_pos,H.firstPath D.period.twoPeriod_pos]
  by_cases equal : D.retained side i = D.retained side j
  · have reverse := equal.symm
    have left : (H.rowNumber i).2 = (H.rowNumber j).2 := equal
    have right : (H.rowNumber j).2 = (H.rowNumber i).2 := reverse
    simp only [scaledEqualityConnector,ite_eq_left left,ite_eq_left right,ite_eq_left equal]
    calc
      _ = (q : P.field.K)^2 *
          (H.leftGauge i * H.leftGauge i ^ (D.period.twoPeriod-1)) *
          (H.leftGauge j * H.leftGauge j ^ (D.period.twoPeriod-1)) := by ring
      _ = _ := by
        rw [← pow_succ',← pow_succ',Nat.sub_add_cancel D.period.twoPeriod_pos,
          H.leftRoot,H.leftRoot,mul_one,mul_one]
  · have left : (H.rowNumber i).2 ≠ (H.rowNumber j).2 := equal
    simp only [scaledEqualityConnector,ite_eq_right left,ite_eq_right equal,mul_zero,zero_mul]

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
