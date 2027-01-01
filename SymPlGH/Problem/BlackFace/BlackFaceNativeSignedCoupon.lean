module

public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# The native signed-edge coupon on its class ports

A typed right fan, a square edge and a typed left return give
the charged class kernel. Each inverse phase cancels only on
its own class fibre, with the two fibre cardinalities retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped BigOperators Matrix Classical

/-- Compensated rectangular class compression in the exact field. -/
theorem checkerboard_signed_compression {F L R I J : Type} [Field F]
    [Fintype L] [Fintype R] [DecidableEq I] [DecidableEq J]
    (leftOf : L → I) (rightOf : R → J) (leftCount rightCount : ℕ)
    (left_width : ∀ i, (Finset.univ.filter (fun x : L => leftOf x = i)).card = leftCount)
    (right_width : ∀ j, (Finset.univ.filter (fun y : R => rightOf y = j)).card = rightCount)
    (leftPhase : L → F) (rightPhase : R → F) (leftScale rightScale : F)
    (LeftLive : ∀ x, leftPhase x ≠ 0) (RightLive : ∀ y, rightPhase y ≠ 0)
    (left : Matrix I L F) (edge : Matrix L R F) (right : Matrix R J F) (core : Matrix I J F)
    (leftRead : ∀ i x, left i x = if leftOf x = i then leftScale * (leftPhase x)⁻¹ else 0)
    (edgeRead : ∀ x y, edge x y = leftPhase x * rightPhase y * core (leftOf x) (rightOf y))
    (rightRead : ∀ y j, right y j = if rightOf y = j then rightScale * (rightPhase y)⁻¹ else 0) :
    left * edge * right = (((leftCount : F) * leftScale) * ((rightCount : F) * rightScale)) • core := by
  let Lscale := (leftCount : F) * leftScale
  have first (i : I) (y : R) : (left * edge) i y = Lscale * rightPhase y * core i (rightOf y) := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ x : L, if leftOf x = i then leftScale * (rightPhase y * core i (rightOf y)) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases same : leftOf x = i
        · rw [leftRead,ite_eq_left same,edgeRead,same]
          calc
            _ = leftScale * ((leftPhase x)⁻¹ * leftPhase x) * (rightPhase y * core i (rightOf y)) := by ac_rfl
            _ = _ := by simp only [inv_mul_cancel₀ (LeftLive x),mul_one,ite_true]
        · rw [leftRead,ite_eq_right same,zero_mul,ite_eq_right same]
      _ = _ := by
        rw [← Finset.sum_filter,Finset.sum_const,left_width,nsmul_eq_mul]
        unfold Lscale
        ac_rfl
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = ∑ y : R, if rightOf y = j then (Lscale * rightScale) * core i j else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases same : rightOf y = j
      · rw [first,rightRead,ite_eq_left same,same]
        calc
          _ = (Lscale * rightScale) * (rightPhase y * (rightPhase y)⁻¹) * core i j := by ac_rfl
          _ = _ := by simp only [mul_inv_cancel₀ (RightLive y),mul_one,ite_true]
      · rw [rightRead,ite_eq_right same,mul_zero,ite_eq_right same]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,right_width,nsmul_eq_mul]
      unfold Lscale
      ring

namespace MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {L T I J : Type} [Fintype L] [Fintype T] [DecidableEq I] [DecidableEq J]
variable {leftSide rightSide : Bool}
variable {a b c e : Fin 1 → R.PortCurrent}
local notation "one[" v "]" => (fun _ : Fin 1 => v)
local notation "Pin" => Fin 1 → Fin l ⊕ Fin r

variable (right : MarkedRectangularOperator R one[rightSide] one[rightSide] a b)
variable (edge : MarkedRectangularOperator R one[rightSide] one[leftSide] b c)
variable (left : MarkedRectangularOperator R one[leftSide] one[leftSide] c e)

end MarkedRectangularOperator
end SymPlGH.TwoSorted
