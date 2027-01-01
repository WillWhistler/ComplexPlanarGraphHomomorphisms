module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedDegreeSelection

/-!
# Kowalczyk's diagonal-finisher chains

These are the exact ordered two-port transfer matrices of the three
planar chains in Kowalczyk's thesis, Lemma 38 and Figure 4.2. A binary
generator `[a,1,b]` is alternated with binary diagonal recognizers
`[x,0,y]`. The equations are independent of a graph embedding or a
particular field presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type} [Field K]

/-- Ordered symmetric binary generator `[a,1,b]`. -/
def guoWilliamsGenerator (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, 1; 1, b]

/-- Ordered binary recognizer `[x,0,y]`. -/
def guoWilliamsDiagonal (x y : K) : Matrix (Fin 2) (Fin 2) K :=
  !![x, 0; 0, y]

/-- The two-generator chain in Figure 4.2(a). -/
def guoWilliamsFinisherOne (a b x y : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * guoWilliamsDiagonal x y *
    guoWilliamsGenerator a b

/-- The four-generator chain in Figure 4.2(b). -/
def guoWilliamsFinisherTwo (a b tx ty gx gy : K) :
    Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * guoWilliamsDiagonal gx gy *
    guoWilliamsGenerator a b * guoWilliamsDiagonal tx ty *
      guoWilliamsGenerator a b * guoWilliamsDiagonal gx gy *
        guoWilliamsGenerator a b

/-- The six-generator chain in Figure 4.2(c). -/
def guoWilliamsFinisherThree
    (a b tx ty gx gy px py : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * guoWilliamsDiagonal px py *
    guoWilliamsGenerator a b * guoWilliamsDiagonal gx gy *
      guoWilliamsGenerator a b * guoWilliamsDiagonal tx ty *
        guoWilliamsGenerator a b * guoWilliamsDiagonal gx gy *
          guoWilliamsGenerator a b * guoWilliamsDiagonal px py *
            guoWilliamsGenerator a b

omit [Field K] in
private theorem guoWilliams_matrix_ext
    (M N : Matrix (Fin 2) (Fin 2) K)
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The `a=0`, `b≠0` first finisher has the exact published
generator table `[b⁻¹,1,2b]`. -/
theorem guoWilliamsFinisherOne_zero_left
    (b : K) (hb : b ≠ 0) :
    guoWilliamsFinisherOne (0 : K) b b b⁻¹ =
      guoWilliamsGenerator b⁻¹ (2 * b) := by
  apply guoWilliams_matrix_ext
  all_goals
    simp [guoWilliamsFinisherOne, guoWilliamsGenerator,
      guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      hb, two_mul]

/-- The symmetric zero-right case of the first finisher. -/
theorem guoWilliamsFinisherOne_zero_right
    (a : K) (ha : a ≠ 0) :
    guoWilliamsFinisherOne a (0 : K) a⁻¹ a =
      guoWilliamsGenerator (2 * a) a⁻¹ := by
  apply guoWilliams_matrix_ext
  all_goals
    simp [guoWilliamsFinisherOne, guoWilliamsGenerator,
      guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      ha, two_mul]

/-- When `ab=-1`, the second finisher produces the intermediate
generator `[0,1,5/(2a)]` with its printed diagonal weights. -/
theorem guoWilliamsFinisherTwo_product_neg_one
    [CharZero K] (a b : K) (hab : a * b = -1) :
    guoWilliamsFinisherTwo a b
      ((6 * a)⁻¹) (-(a / 24)) (-(3 / a)) a =
        guoWilliamsGenerator 0 (5 / (2 * a)) := by
  have ha : a ≠ 0 := by
    intro hzero
    simp [hzero] at hab
  have hb : b = -(a⁻¹) := by
    apply (mul_left_cancel₀ ha)
    calc
      a * b = -1 := hab
      _ = a * -(a⁻¹) := by field_simp [ha]
  subst b
  apply guoWilliams_matrix_ext
  all_goals
    simp [guoWilliamsFinisherTwo, guoWilliamsGenerator,
      guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [ha]
    ring

private theorem guoWilliams_cube_cancel
    (a b : K)
    (h : (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3) ≠ 0) :
    -(b * a * (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹) -
          b ^ 2 * a ^ 2 *
            (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹ * 2 +
        b ^ 3 * a ^ 3 *
          (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹ * 2 +
      b ^ 4 * a ^ 4 *
        (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹ -
    b ^ 5 * a ^ 5 *
      (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹ +
    (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3)⁻¹ =
      1 + b * a * 2 + b ^ 2 * a ^ 2 := by
  field_simp [h]
  ring

/-- Away from `ab=0,±1`, the third finisher produces the exact
vertex-cover generator `[0,1,1]`. Its five diagonal recognizers are
ordered `ρ,γ,θ,γ,ρ` between six copies of `[a,1,b]`. -/
theorem guoWilliamsFinisherThree_vertexCover
    [CharZero K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hone : a * b ≠ 1) (hneg : a * b ≠ -1) :
    guoWilliamsFinisherThree a b
      ((a * b + 1) / (1 - a * b))
      (-(a ^ 2 * ((a * b + 1) / (1 - a * b))))
      (-(a⁻¹ ^ 2))
      ((b * (1 + a * b))⁻¹)
      (-(b / (a * b - 1)))
      (a / (a * b - 1)) =
        guoWilliamsGenerator 0 1 := by
  have hplus : 1 + a * b ≠ 0 := by
    intro hzero
    apply hneg
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hzero)
  have hplus' : 1 + b * a ≠ 0 := by
    simpa [mul_comm] using hplus
  have hminus : a * b - 1 ≠ 0 := by
    intro hzero
    apply hone
    exact sub_eq_zero.mp hzero
  have hminus' : 1 - a * b ≠ 0 := by
    intro hzero
    apply hone
    exact (sub_eq_zero.mp hzero).symm
  have hcube :
      (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3) =
        (1 - a * b) ^ 3 := by ring
  have hcubenz :
      (1 - b * a * 3 + b ^ 2 * a ^ 2 * 3 - b ^ 3 * a ^ 3) ≠ 0 := by
    rw [hcube]
    exact pow_ne_zero 3 hminus'
  apply guoWilliams_matrix_ext
  all_goals
    simp [guoWilliamsFinisherThree, guoWilliamsGenerator,
      guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [ha, hb, hplus, hplus', hminus, hminus', hcubenz]
  case h00 => ring
  case h01 => ring
  case h10 =>
    ring_nf
    exact guoWilliams_cube_cancel a b hcubenz
  case h11 =>
    ring_nf
    exact guoWilliams_cube_cancel a b hcubenz

/-- Algebraic binary signatures obtainable by chaining a starting
generator through arbitrary diagonal recognizers. This is a semantic
closure; a physical reduction must still realize and eliminate those
recognizers with costed planar gadgets. -/
inductive GuoWilliamsDiagonalClosure
    (seed : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K → Prop where
  | seed : GuoWilliamsDiagonalClosure seed seed
  | join {left right : Matrix (Fin 2) (Fin 2) K}
      (hleft : GuoWilliamsDiagonalClosure seed left)
      (hright : GuoWilliamsDiagonalClosure seed right)
      (x y : K) :
      GuoWilliamsDiagonalClosure seed
        (left * guoWilliamsDiagonal x y * right)

end SymPlGH.Bridge
