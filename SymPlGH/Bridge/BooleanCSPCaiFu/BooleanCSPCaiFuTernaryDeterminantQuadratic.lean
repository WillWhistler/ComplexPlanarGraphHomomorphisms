module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDependentUnarySections

/-!
# The quadratic determinant in Cai–Fu Lemma 7.3

Contracting one port of a ternary Boolean table gives a binary
matrix. Its determinant is a quadratic in the unary weight. Three
distinct normalized weights with zero determinants force all three
coefficients to vanish, which is precisely equations (7.43)--(7.44)
for the first physical port. The other ports follow by reindexing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

variable {K : Type} [Field K]

/-- The determinant of the first-port `[1,w]` contraction, with
the surviving second and third ports in row and column order. -/
def caiFuTernaryFirstDet
    (table : (Fin 3 → Fin 2) → K) (weight : K) : K :=
  let contracted := caiFuFirstUnaryContraction table weight
  contracted ![0, 0] * contracted ![1, 1] -
    contracted ![0, 1] * contracted ![1, 0]

/-- Constant coefficient of the contraction determinant. -/
def caiFuTernaryFirstDetCoeff0
    (table : (Fin 3 → Fin 2) → K) : K :=
  table (Fin.cons 0 ![0, 0]) *
      table (Fin.cons 0 ![1, 1]) -
    table (Fin.cons 0 ![0, 1]) *
      table (Fin.cons 0 ![1, 0])

/-- Linear coefficient of the contraction determinant. -/
def caiFuTernaryFirstDetCoeff1
    (table : (Fin 3 → Fin 2) → K) : K :=
  table (Fin.cons 0 ![0, 0]) *
      table (Fin.cons 1 ![1, 1]) +
    table (Fin.cons 1 ![0, 0]) *
      table (Fin.cons 0 ![1, 1]) -
    table (Fin.cons 0 ![0, 1]) *
      table (Fin.cons 1 ![1, 0]) -
    table (Fin.cons 1 ![0, 1]) *
      table (Fin.cons 0 ![1, 0])

/-- Quadratic coefficient of the contraction determinant. -/
def caiFuTernaryFirstDetCoeff2
    (table : (Fin 3 → Fin 2) → K) : K :=
  table (Fin.cons 1 ![0, 0]) *
      table (Fin.cons 1 ![1, 1]) -
    table (Fin.cons 1 ![0, 1]) *
      table (Fin.cons 1 ![1, 0])

/-- Cai–Fu (7.43): exact determinant expansion in the normalized
unary weight. -/
theorem caiFuTernaryFirstDet_quadratic
    (table : (Fin 3 → Fin 2) → K) (weight : K) :
    caiFuTernaryFirstDet table weight =
      caiFuTernaryFirstDetCoeff0 table +
        caiFuTernaryFirstDetCoeff1 table * weight +
        caiFuTernaryFirstDetCoeff2 table * weight ^ 2 := by
  unfold caiFuTernaryFirstDet
    caiFuTernaryFirstDetCoeff0
    caiFuTernaryFirstDetCoeff1
    caiFuTernaryFirstDetCoeff2
    caiFuFirstUnaryContraction
  ring

/-- A degree-two scalar expression cannot vanish at three distinct
field elements unless all three coefficients vanish. -/
theorem caiFuQuadratic_threeDistinctZeros
    (constant linear quadratic a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : constant + linear * a + quadratic * a ^ 2 = 0)
    (hb : constant + linear * b + quadratic * b ^ 2 = 0)
    (hc : constant + linear * c + quadratic * c ^ 2 = 0) :
    constant = 0 ∧ linear = 0 ∧ quadratic = 0 := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hAB : linear + quadratic * (a + b) = 0 := by
    have h : (a - b) *
        (linear + quadratic * (a + b)) = 0 := by
      calc
        _ = (constant + linear * a +
              quadratic * a ^ 2) -
            (constant + linear * b +
              quadratic * b ^ 2) := by ring
        _ = 0 := by rw [ha, hb]; ring
    exact (mul_eq_zero.mp h).resolve_left hab'
  have hAC : linear + quadratic * (a + c) = 0 := by
    have h : (a - c) *
        (linear + quadratic * (a + c)) = 0 := by
      calc
        _ = (constant + linear * a +
              quadratic * a ^ 2) -
            (constant + linear * c +
              quadratic * c ^ 2) := by ring
        _ = 0 := by rw [ha, hc]; ring
    exact (mul_eq_zero.mp h).resolve_left hac'
  have hquadratic : quadratic = 0 := by
    have h : quadratic * (b - c) = 0 := by
      calc
        _ = (linear + quadratic * (a + b)) -
            (linear + quadratic * (a + c)) := by ring
        _ = 0 := by rw [hAB, hAC]; ring
    exact (mul_eq_zero.mp h).resolve_right hbc'
  have hlinear : linear = 0 := by
    simpa only [hquadratic, zero_mul, add_zero]
      using hAB
  have hconstant : constant = 0 := by
    simpa only [hlinear, hquadratic, zero_mul,
      add_zero] using ha
  exact ⟨hconstant, hlinear, hquadratic⟩

/-- Cai–Fu (7.44), first-port form: three distinct normalized
unary contractions with singular binary matrices force each
coefficient of their determinant polynomial to vanish. -/
theorem caiFuTernaryFirstDet_threeWeights_coefficients
    (table : (Fin 3 → Fin 2) → K)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : caiFuTernaryFirstDet table a = 0)
    (hb : caiFuTernaryFirstDet table b = 0)
    (hc : caiFuTernaryFirstDet table c = 0) :
    caiFuTernaryFirstDetCoeff0 table = 0 ∧
      caiFuTernaryFirstDetCoeff1 table = 0 ∧
      caiFuTernaryFirstDetCoeff2 table = 0 := by
  rw [caiFuTernaryFirstDet_quadratic] at ha hb hc
  exact caiFuQuadratic_threeDistinctZeros
    (caiFuTernaryFirstDetCoeff0 table)
    (caiFuTernaryFirstDetCoeff1 table)
    (caiFuTernaryFirstDetCoeff2 table)
    a b c hab hac hbc ha hb hc

end SymPlGH.Bridge
