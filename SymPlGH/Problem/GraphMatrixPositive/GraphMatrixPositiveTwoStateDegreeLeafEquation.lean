module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafFactor
public import Mathlib.Tactic

/-!
# Exact degree-leaf value formula

The `k` parallel copies of every source edge and `t` private leaves at
each endpoint occurrence give a bivariate degree/selected-edge fiber
sum. Each loop has two endpoint occurrences, and each stored edge is
counted separately.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The bounded fiber expression for the degree-leaf graph. -/
def positiveTwoStateDegreeLeafFiberSum
    (a b c : ℕ) {n : ℕ} (edges : List (Fin n × Fin n))
    (k t : ℕ) : ℚ :=
  ∑ degree ∈ Finset.range (2 * edges.length + 1),
    ∑ selected ∈ Finset.range (edges.length + 1),
      (twoStateFiberCount edges degree selected : ℚ) *
        ((b : ℚ) / (a : ℚ)) ^ (k * degree) *
        (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^ (t * degree) *
        (((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)) ^ (k * selected)

private theorem positiveTwoStateDegreeLeafValue_unfibered
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (edges : List (Fin n × Fin n)) (k t : ℕ) :
    value (fun first second =>
      (positiveTwoStateMatrix a b c first second : ℚ))
      (ofEdges (n + (twoStateDegreeLeafParents edges t).length)
        (twoStateDegreeLeafEdges edges k t)) =
      (a : ℚ) ^ (k * edges.length) *
        (((a + b : ℕ) : ℚ) ^ (2 * edges.length * t)) *
        ∑ assignment : Fin n → Fin 2,
          ((b : ℚ) / (a : ℚ)) ^
              (k * twoStateSelectedDegree edges assignment) *
            (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^
              (t * twoStateSelectedDegree edges assignment) *
            (((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)) ^
              (k * twoStateSelectedEdges edges assignment) := by
  rw [twoStateDegreeLeafCode_value]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [positiveTwoState_edgeWeight_factor a b c ha hb]
  rw [positiveTwoStateDegreeLeafProduct_factor a b c ha hb]
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm edges.length k,
    Nat.mul_comm (twoStateSelectedDegree edges assignment) k,
    Nat.mul_comm (twoStateSelectedEdges edges assignment) k]
  ring

/-- The exact rational value of the checked degree-leaf graph is its
bounded degree/selected-edge fiber sum times the two inactive factors.
This algebraic identity requires `a,b>0`; distinct interpolation nodes
are separate from the value identity. -/
theorem positiveTwoStateDegreeLeafCode_value
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (source : Code) (k t : ℕ) :
    value (fun first second =>
      (positiveTwoStateMatrix a b c first second : ℚ))
      (twoStateDegreeLeafCode source k t) =
      (a : ℚ) ^ (k * (edgesOfCode source).length) *
        (((a + b : ℕ) : ℚ) ^
          (2 * (edgesOfCode source).length * t)) *
        positiveTwoStateDegreeLeafFiberSum a b c
          (edgesOfCode source) k t := by
  let edges := edgesOfCode source
  have hvalue := positiveTwoStateDegreeLeafValue_unfibered
    a b c ha hb edges k t
  let f : ℕ → ℕ → ℚ := fun degree selected =>
    ((b : ℚ) / (a : ℚ)) ^ (k * degree) *
      (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^ (t * degree) *
      (((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)) ^ (k * selected)
  have hfiber := twoState_sum_eq_fiber_sum edges f
  change _ = _ * _ * positiveTwoStateDegreeLeafFiberSum a b c edges k t
  dsimp only [twoStateDegreeLeafCode]
  rw [hvalue]
  congr 1
  simpa only [positiveTwoStateDegreeLeafFiberSum, f,
    nsmul_eq_mul, mul_assoc] using hfiber

/-- Casting a natural graph-matrix sum to rationals commutes with its
finite sum and product. -/
theorem positiveTwoState_value_natCast
    (a b c : ℕ) (source : Code) :
    ((value (positiveTwoStateMatrix a b c) source : ℕ) : ℚ) =
      value (fun first second =>
        (positiveTwoStateMatrix a b c first second : ℚ)) source := by
  rw [value_eq_sum, value_eq_sum]
  push_cast
  rfl

end SymPlGH.Problem.GraphMatrix
