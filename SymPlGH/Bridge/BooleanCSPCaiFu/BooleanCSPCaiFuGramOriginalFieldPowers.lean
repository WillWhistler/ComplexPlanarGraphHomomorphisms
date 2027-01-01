module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryGramPowerQuery
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic

/-!
# Original-field two-coordinate powers of a binary Gram

Cayley–Hamilton gives every positive physical Gram-chain table as a
linear combination of the unit right equality and one Gram table.
The coefficients are computed from trace and determinant in the exact
source field; no characteristic roots or field extension are chosen.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix BigOperators

variable {K : Type*} [Field K]

/-- The literal two-by-two Cayley–Hamilton identity. -/
theorem binaryMatrix_cayleyHamilton
    (G : Matrix (Fin 2) (Fin 2) K) :
    G.det • (1 : Matrix (Fin 2) (Fin 2) K) =
      G.trace • G - G * G := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] at * <;> ring

/-- Original-field coordinates of G^n in the basis I,G. -/
def binaryMatrixPowerPair (trace det : K) : ℕ → K × K
  | 0 => (1, 0)
  | n + 1 =>
      let prior := binaryMatrixPowerPair trace det n
      (-det * prior.2, prior.1 + trace * prior.2)

/-- The power pair at exponent zero is `(1, 0)`. -/
@[simp] theorem binaryMatrixPowerPair_zero (trace det : K) :
    binaryMatrixPowerPair trace det 0 = (1,0) := rfl

/-- The power coefficient pair `(p, q)` at `n + 1` is `(-det * q, p + trace * q)` in terms of the
    pair at `n`. -/
@[simp] theorem binaryMatrixPowerPair_succ (trace det : K) (n : ℕ) :
    binaryMatrixPowerPair trace det (n+1) =
      (-det * (binaryMatrixPowerPair trace det n).2,
        (binaryMatrixPowerPair trace det n).1 +
          trace * (binaryMatrixPowerPair trace det n).2) := rfl

/-- The physical n-block table has exact scalar coordinates over K. -/
theorem binaryMatrixPower_eq_pair
    (G : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    G ^ n =
      (binaryMatrixPowerPair G.trace G.det n).1 •
        (1 : Matrix (Fin 2) (Fin 2) K) +
      (binaryMatrixPowerPair G.trace G.det n).2 • G := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, add_mul, smul_mul_assoc, one_mul,
        smul_mul_assoc, ← pow_two]
      have square : G ^ 2 = G.trace • G - G.det •
          (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [pow_two]
        apply (eq_sub_iff_add_eq).mpr
        have h := (eq_sub_iff_add_eq).mp (binaryMatrix_cayleyHamilton G)
        simpa only [add_comm] using h
      rw [square]
      simp only [binaryMatrixPowerPair_succ,
        smul_sub, smul_smul, add_smul]
      module

/-- In the infinite projective-order branch every positive power has
a nonzero coefficient on `G`. This remains true at repeated roots. -/
theorem binaryMatrixPowerPair_second_ne_zero
    (G : Matrix (Fin 2) (Fin 2) K)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : K,
      G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) K))
    (n : ℕ) (hn : 0 < n) :
    (binaryMatrixPowerPair G.trace G.det n).2 ≠ 0 := by
  intro hz
  have h := binaryMatrixPower_eq_pair G n
  rw [hz, zero_smul, add_zero] at h
  exact noScalar n hn _ h

/-- Distinct positive powers of an invertible transition cannot be
projectively proportional when no positive power is scalar. -/
theorem binaryMatrixPowers_not_proportional
    (G : Matrix (Fin 2) (Fin 2) K)
    (hdet : G.det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : K,
      G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) K))
    {i j : ℕ} (hij : i < j) (scale : K) :
    G ^ j ≠ scale • G ^ i := by
  intro hproportional
  have hunit : IsUnit (G ^ i).det := by
    rw [Matrix.det_pow]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hdet)
  have hpower : G ^ (j - i) * G ^ i = G ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hij)]
  have hscalar : G ^ (j - i) =
      scale • (1 : Matrix (Fin 2) (Fin 2) K) := by
    calc
      _ = (G ^ (j - i) * G ^ i) * (G ^ i)⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right
          (G ^ i) (G ^ (j - i)) hunit).symm
      _ = (scale • G ^ i) * (G ^ i)⁻¹ := by rw [hpower, hproportional]
      _ = scale • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [Matrix.smul_mul, Matrix.mul_nonsing_inv _ hunit]
  exact noScalar (j - i) (by omega) scale hscalar

/-- The exact original-field slopes of the powers are all distinct.
This is the finite Lagrange input needed for simultaneous replacement
of a source-wide family of temporary right equality rows. -/
theorem binaryMatrixPowerPair_slopes_distinct
    (G : Matrix (Fin 2) (Fin 2) K)
    (hdet : G.det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : K,
      G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) K))
    {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    (binaryMatrixPowerPair G.trace G.det i).1 /
        (binaryMatrixPowerPair G.trace G.det i).2 ≠
      (binaryMatrixPowerPair G.trace G.det j).1 /
        (binaryMatrixPowerPair G.trace G.det j).2 := by
  let first := binaryMatrixPowerPair G.trace G.det i
  let second := binaryMatrixPowerPair G.trace G.det j
  have hfirst : first.2 ≠ 0 :=
    binaryMatrixPowerPair_second_ne_zero G noScalar i hi
  have hsecond : second.2 ≠ 0 :=
    binaryMatrixPowerPair_second_ne_zero G noScalar j (by omega)
  intro heq
  have hcross : first.1 * second.2 = second.1 * first.2 :=
    (div_eq_div_iff hfirst hsecond).mp heq
  let scale := second.2 / first.2
  have hfirstScale : scale * first.1 = second.1 := by
    dsimp [scale]
    field_simp [hfirst]
    simpa [mul_comm] using hcross
  have hsecondScale : scale * first.2 = second.2 := by
    dsimp [scale]
    field_simp [hfirst]
  have hproportional : G ^ j = scale • G ^ i := by
    rw [binaryMatrixPower_eq_pair G i,
      binaryMatrixPower_eq_pair G j]
    change second.1 • (1 : Matrix (Fin 2) (Fin 2) K) +
        second.2 • G =
      scale • (first.1 • (1 : Matrix (Fin 2) (Fin 2) K) +
        first.2 • G)
    rw [smul_add, smul_smul, smul_smul,
      hfirstScale, hsecondScale]
  exact binaryMatrixPowers_not_proportional G hdet noScalar
    hij scale hproportional

end SymPlGH.Bridge
