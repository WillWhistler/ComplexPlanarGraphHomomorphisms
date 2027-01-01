module

public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Problem.Paid.PaidOppositeDiamond
public import SymPlGH.Problem.UniformNeutralQuotient

/-!
# Exact scalar of a diamond on a uniform twin quotient

Each internal series vertex contributes the common multiplicity.
The diamond contributes two more such sums. At each of its four
vertices the total arm degree is the phase period, so all local
root-of-unity phases cancel over the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TypedPendant
open scoped BigOperators Classical Matrix

variable {C K : Type} [Fintype C] [Field K] {q : ℕ}

private theorem diamondArms_cancel_phases
    (period : ℕ) (positive : 0 < period)
    (scale a b x y hax hbx hay hby : K)
    (ha : a ^ period = 1) (hb : b ^ period = 1) (hx : x ^ period = 1) (hy : y ^ period = 1) :
    (scale * (a * hax * x)) * (scale * (b * hbx * x)) ^ (period - 1) *
      (scale * (a * hay * y)) ^ (period - 1) * (scale * (b * hby * y)) =
    (scale ^ period) ^ 2 * (hax * hbx ^ (period - 1) * hay ^ (period - 1) * hby) := by
  let e := period - 1
  have next : e + 1 = period := Nat.sub_add_cancel positive
  calc
    _ = (scale ^ (e+1)) ^ 2 * (a ^ (e+1) * b ^ (e+1) * x ^ (e+1) * y ^ (e+1)) *
        (hax * hbx ^ e * hay ^ e * hby) := by
      change (scale * (a * hax * x)) * (scale * (b * hbx * x)) ^ e *
        (scale * (a * hay * y)) ^ e * (scale * (b * hby * y)) = _
      simp only [pow_add, pow_one, mul_pow]
      ring
    _ = _ := by rw [next, ha, hb, hx, hy]; simp only [mul_one, e]

/-- A paid diamond on a phased pullback is the class diamond
times the explicit scalar for the arm and private-vertex counts. -/
theorem paidDiamondTable_eq_uniformClassDiamond
    (A S : Matrix C C K) (row col : Set C)
    (rowClass : row → Fin q) (colClass : col → Fin q)
    (rowPhase : row → K) (colPhase : col → K)
    (width : ℕ) (fibres : ∀ a, Nat.card {i : row // rowClass i = a} = width)
    (H B : Matrix (Fin q) (Fin q) K) (period : ℕ) (positive : 0 < period)
    (scale returnScale : K)
    (leftTorsion : ∀ a, rowPhase a ^ period = 1) (rightTorsion : ∀ a, colPhase a ^ period = 1)
    (crossRead : ∀ a : row, ∀ j : col,
      A a.val j.val = scale * (rowPhase a * H (rowClass a) (colClass j) * colPhase j))
    (returnRead : ∀ a b : row, S a.val b.val = returnScale * B (rowClass a) (rowClass b))
    (x y : col) :
    paidDiamondTable A S row period x.val y.val =
      ((scale ^ period) ^ 2 * returnScale * (width : K) ^ 2) *
        oppositeDiamondFieldKernel period Hᵀ B (colClass x) (colClass y) := by
  let f (a b : Fin q) := B a b *
    (H a (colClass x) * H b (colClass x) ^ (period-1) *
      H a (colClass y) ^ (period-1) * H b (colClass y))
  have each (a b : row) :
      S a.val b.val * (A a.val x.val * A b.val x.val ^ (period-1) *
        A a.val y.val ^ (period-1) * A b.val y.val) =
      ((scale ^ period) ^ 2 * returnScale) * f (rowClass a) (rowClass b) := by
    rw [returnRead, crossRead, crossRead, crossRead, crossRead,
      diamondArms_cancel_phases period positive scale (rowPhase a) (rowPhase b) (colPhase x) (colPhase y)
        _ _ _ _ (leftTorsion a) (leftTorsion b) (rightTorsion x) (rightTorsion y)]
    unfold f
    ring
  have sum_classes : (∑ a : row, ∑ b : row, f (rowClass a) (rowClass b)) =
      (width : K) ^ 2 * ∑ a, ∑ b, f a b := by
    calc
      _ = ∑ a : row, (width : K) * ∑ b, f (rowClass a) b :=
        Finset.sum_congr rfl (fun a _ => sum_uniformTwinFibres rowClass width fibres (f (rowClass a)))
      _ = _ := by
        rw [← Finset.mul_sum, sum_uniformTwinFibres rowClass width fibres (fun a => ∑ b, f a b)]
        ring
  change (∑ a : row, ∑ b : row, _) = _ * ∑ a, ∑ b, f a b
  simp_rw [each, ← Finset.mul_sum]
  rw [sum_classes]
  ring

end SymPlGH.TwoSorted
