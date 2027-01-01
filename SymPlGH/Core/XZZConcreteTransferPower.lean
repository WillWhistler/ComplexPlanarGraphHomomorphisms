module

public import SymPlGH.Core.XZZQuadraticConjugation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.Linarith

/-!
# The rational transfer and cap matrices in XZZ Section 3.2

The device table and the three cap rows are the literal integer
matrices printed on pp. 118–119. Their matrix powers are rational
despite the irrational spectral coordinates used for interpolation.
The graph source proves that its physical four-port and cap gadgets
have these matrices; this file handles their finite algebra.
-/

@[expose] public section

namespace SymPlGH.XZZ

open Matrix
open scoped BigOperators

/-- The four-by-four Fig. 3 table in paper port order. -/
def xzzTransfer : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 0;
     38, 64, 38, 64;
     38, 38, 64, 64;
     38, 64, 64, 107]

/-- Equation (5)'s three rows acting on the lexicographic sixteen-state
boundary vector, with `Fin 4 × Fin 4` flattened in row-major order. -/
def xzzCapRows : Matrix (Fin 3) (Fin 16) ℚ :=
  !![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 2, 2, 0, 1, 2, 2;
     0, 0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 2, 0, 2, 2, 4]

/-- The 16-vector after `s` device steps from the degenerate `B₀`
edge. Its `(left,right)` entry is the right/left matrix entry of
`A^s` except in the first left block, which the cap annihilates. -/
def xzzTransferBoundary (s : ℕ) : Fin 16 → ℚ :=
  fun index =>
    let pair := finProdFinEquiv.symm index
    (xzzTransfer ^ s) pair.2 pair.1

/-- The three paper cap values obtained from the rational transfer. -/
def xzzCappedTransfer (s : ℕ) : Fin 3 → ℚ :=
  xzzCapRows.mulVec (xzzTransferBoundary s)

/-- The transfer has a zero eigenvalue and the three nonzero roots of
`T³−235T²+8156T−70772`. -/
theorem xzzTransfer_quartic_identity :
    xzzTransfer ^ 4 =
      235 * xzzTransfer ^ 3 -
        8156 * xzzTransfer ^ 2 +
          70772 * xzzTransfer := by
  decide +kernel

/-- The powers of the transfer matrix satisfy a linear recurrence of order four. -/
theorem xzzTransfer_recurrence (s : ℕ) :
    xzzTransfer ^ (s + 4) =
      235 * xzzTransfer ^ (s + 3) -
        8156 * xzzTransfer ^ (s + 2) +
          70772 * xzzTransfer ^ (s + 1) := by
  calc
    xzzTransfer ^ (s + 4) =
        xzzTransfer ^ s * xzzTransfer ^ 4 := by rw [pow_add]
    _ = xzzTransfer ^ s *
        (235 * xzzTransfer ^ 3 -
          8156 * xzzTransfer ^ 2 + 70772 * xzzTransfer) := by
            rw [xzzTransfer_quartic_identity]
    _ = 235 * xzzTransfer ^ (s + 3) -
          8156 * xzzTransfer ^ (s + 2) +
            70772 * xzzTransfer ^ (s + 1) := by
      have h3 : xzzTransfer ^ s * (235 * xzzTransfer ^ 3) =
          235 * xzzTransfer ^ (s + 3) := by
        rw [pow_add]
        noncomm_ring
      have h2 : xzzTransfer ^ s * (8156 * xzzTransfer ^ 2) =
          8156 * xzzTransfer ^ (s + 2) := by
        rw [pow_add]
        noncomm_ring
      have h1 : xzzTransfer ^ s * (70772 * xzzTransfer) =
          70772 * xzzTransfer ^ (s + 1) := by
        rw [pow_succ]
        noncomm_ring
      simp only [mul_add, mul_sub, h3, h2, h1]

/-- The boundary transfers satisfy the order-four recurrence. -/
theorem xzzTransferBoundary_recurrence (s : ℕ) :
    xzzTransferBoundary (s + 4) =
      (235 : ℚ) • xzzTransferBoundary (s + 3) -
        (8156 : ℚ) • xzzTransferBoundary (s + 2) +
          (70772 : ℚ) • xzzTransferBoundary (s + 1) := by
  funext index
  simp only [xzzTransferBoundary, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [xzzTransfer_recurrence]
  simp [Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.ofNat_apply]

/-- The capped transfers satisfy the order-four recurrence. -/
theorem xzzCappedTransfer_recurrence (s : ℕ) :
    xzzCappedTransfer (s + 4) =
      (235 : ℚ) • xzzCappedTransfer (s + 3) -
        (8156 : ℚ) • xzzCappedTransfer (s + 2) +
          (70772 : ℚ) • xzzCappedTransfer (s + 1) := by
  unfold xzzCappedTransfer
  rw [xzzTransferBoundary_recurrence]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul]

/-- Four exact starting rows; they determine the capped sequence by
the quartic transfer recurrence. -/
theorem xzzCappedTransfer_initial (s : Fin 4) :
    xzzCappedTransfer s.val =
      (![![3, 5, 8],
         ![567, 866, 1272],
         ![110337, 166366, 242036],
         ![21517059, 32386774, 47070204]] :
           Fin 4 → Fin 3 → ℚ) s := by
  fin_cases s <;> funext k <;> fin_cases k <;>
    decide +kernel

/-- The zero-eigenvalue term is absent from the anchored cap sequence:
its cubic recurrence already holds at `s = 0`. -/
theorem xzzCappedTransfer_cubic_recurrence (s : ℕ) :
    xzzCappedTransfer (s + 3) =
      (235 : ℚ) • xzzCappedTransfer (s + 2) -
        (8156 : ℚ) • xzzCappedTransfer (s + 1) +
          (70772 : ℚ) • xzzCappedTransfer s := by
  cases s with
  | zero =>
      have h0 : xzzCappedTransfer 0 = ![3, 5, 8] := by
        simpa using xzzCappedTransfer_initial 0
      have h1 : xzzCappedTransfer 1 = ![567, 866, 1272] := by
        simpa using xzzCappedTransfer_initial 1
      have h2 : xzzCappedTransfer 2 =
          ![110337, 166366, 242036] := by
        simpa using xzzCappedTransfer_initial 2
      have h3 : xzzCappedTransfer 3 =
          ![21517059, 32386774, 47070204] := by
        simpa using xzzCappedTransfer_initial 3
      funext k
      simp only [Nat.zero_add, h0, h1, h2, h3,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      fin_cases k <;> norm_num
  | succ n =>
      simpa [Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        xzzCappedTransfer_recurrence n

/-- The paper's three nonzero eigenvalues in fixed order. -/
noncomputable def xzzEigen : Fin 3 → ℝ :=
  ![xzzAlpha, xzzBeta, xzzGamma]

private theorem xzzEigen_alpha_ne_beta :
    xzzAlpha ≠ xzzBeta := by
  have hsqrt := Real.sqrt_nonneg (32793 : ℝ)
  intro h
  dsimp [xzzAlpha, xzzBeta] at h
  linarith

private theorem xzzEigen_alpha_ne_gamma :
    xzzAlpha ≠ xzzGamma := by
  have hsqrt : (Real.sqrt (32793 : ℝ)) ^ 2 = 32793 :=
    Real.sq_sqrt (by norm_num)
  intro h
  dsimp [xzzAlpha, xzzGamma] at h
  nlinarith

/-- The eigenvalues are distinct. -/
theorem xzzEigen_injective : Function.Injective xzzEigen := by
  intro i j h
  have hβα : xzzBeta ≠ xzzAlpha := xzzEigen_alpha_ne_beta.symm
  have hγα : xzzGamma ≠ xzzAlpha := xzzEigen_alpha_ne_gamma.symm
  have hγβ : xzzGamma ≠ xzzBeta := xzzBeta_ne_xzzGamma.symm
  fin_cases i <;> fin_cases j <;>
    simp_all [xzzEigen, xzzEigen_alpha_ne_beta,
      xzzEigen_alpha_ne_gamma, xzzBeta_ne_xzzGamma]

/-- The first three eigenvalue powers, with modes as rows and times
as columns. -/
noncomputable def xzzEigenVandermonde : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vandermonde xzzEigen

/-- The eigenvalue Vandermonde matrix is invertible. -/
theorem xzzEigenVandermonde_det_ne_zero :
    xzzEigenVandermonde.det ≠ 0 := by
  exact Matrix.det_vandermonde_ne_zero_iff.mpr xzzEigen_injective

/-- The real image of the three exact initial cap rows. -/
def xzzCappedInitialReal : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 567, 110337;
     5, 866, 166366;
     8, 1272, 242036]

/-- The real initial capped matrix has determinant `-250428`. -/
theorem xzzCappedInitialReal_det :
    xzzCappedInitialReal.det = -250428 := by
  norm_num [xzzCappedInitialReal, Matrix.det_fin_three]

/-- The real initial capped matrix is invertible. -/
theorem xzzCappedInitialReal_det_ne_zero :
    xzzCappedInitialReal.det ≠ 0 := by
  rw [xzzCappedInitialReal_det]
  norm_num

/-- The unique spectral coordinate matrix determined by the first
three cap rows. Its construction does not use closed-form square-root
coefficients. -/
noncomputable def xzzEigenCoordinateMatrix :
    Matrix (Fin 3) (Fin 3) ℝ :=
  xzzCappedInitialReal * xzzEigenVandermonde⁻¹

/-- The eigen coordinates times the Vandermonde matrix give the initial capped matrix. -/
theorem xzzEigenCoordinateMatrix_mulV :
    xzzEigenCoordinateMatrix * xzzEigenVandermonde =
      xzzCappedInitialReal := by
  have hunit : IsUnit xzzEigenVandermonde.det :=
    isUnit_iff_ne_zero.mpr xzzEigenVandermonde_det_ne_zero
  simp [xzzEigenCoordinateMatrix, mul_assoc,
    Matrix.nonsing_inv_mul _ hunit]

/-- The eigen coordinate matrix is invertible. -/
theorem xzzEigenCoordinateMatrix_det_ne_zero :
    xzzEigenCoordinateMatrix.det ≠ 0 := by
  have hunit : IsUnit xzzEigenVandermonde.det :=
    isUnit_iff_ne_zero.mpr xzzEigenVandermonde_det_ne_zero
  have hinv : (xzzEigenVandermonde⁻¹).det ≠ 0 := by
    intro hzero
    have hproduct :=
      xzzEigenVandermonde.det_nonsing_inv_mul_det hunit
    rw [hzero] at hproduct
    norm_num at hproduct
  rw [xzzEigenCoordinateMatrix, Matrix.det_mul]
  exact mul_ne_zero xzzCappedInitialReal_det_ne_zero hinv

private theorem xzzBeta_quadratic :
    xzzBeta ^ 2 - 209 * xzzBeta + 2722 = 0 := by
  have hsqrt : (Real.sqrt (32793 : ℝ)) ^ 2 = 32793 :=
    Real.sq_sqrt (by norm_num)
  dsimp [xzzBeta]
  nlinarith

private theorem xzzGamma_quadratic :
    xzzGamma ^ 2 - 209 * xzzGamma + 2722 = 0 := by
  have hsqrt : (Real.sqrt (32793 : ℝ)) ^ 2 = 32793 :=
    Real.sq_sqrt (by norm_num)
  dsimp [xzzGamma]
  nlinarith

/-- Every nonzero device eigenvalue obeys the cubic factor of the
four-state transfer's characteristic polynomial. -/
theorem xzzEigen_cubic (j : Fin 3) :
    xzzEigen j ^ 3 - 235 * xzzEigen j ^ 2 +
      8156 * xzzEigen j - 70772 = 0 := by
  have hfactor (x : ℝ) :
      x ^ 3 - 235 * x ^ 2 + 8156 * x - 70772 =
        (x - 26) * (x ^ 2 - 209 * x + 2722) := by
    ring
  fin_cases j
  · norm_num [xzzEigen, xzzAlpha]
  · simp [xzzEigen, hfactor, xzzBeta_quadratic]
  · simp [xzzEigen, hfactor, xzzGamma_quadratic]

/-- The eigenvalue powers satisfy the cubic recurrence. -/
theorem xzzEigen_power_recurrence (j : Fin 3) (s : ℕ) :
    xzzEigen j ^ (s + 3) =
      235 * xzzEigen j ^ (s + 2) -
        8156 * xzzEigen j ^ (s + 1) +
          70772 * xzzEigen j ^ s := by
  let eigenvalue := xzzEigen j
  have hcubic : eigenvalue ^ 3 =
      235 * eigenvalue ^ 2 - 8156 * eigenvalue + 70772 := by
    have h := xzzEigen_cubic j
    dsimp [eigenvalue] at h ⊢
    linarith
  calc
    eigenvalue ^ (s + 3) = eigenvalue ^ s * eigenvalue ^ 3 := by rw [pow_add]
    _ = eigenvalue ^ s * (235 * eigenvalue ^ 2 - 8156 * eigenvalue + 70772) := by
      rw [hcubic]
    _ = 235 * eigenvalue ^ (s + 2) -
          8156 * eigenvalue ^ (s + 1) + 70772 * eigenvalue ^ s := by
      simp only [pow_add, pow_one]
      ring

/-- Three-mode spectral cap values using the invertible coordinate
matrix determined from exact integer starting rows. -/
noncomputable def xzzSpectralCap (s : ℕ) : Fin 3 → ℝ :=
  xzzEigenCoordinateMatrix.mulVec
    (fun j => xzzEigen j ^ s)

/-- The spectral caps satisfy the cubic recurrence. -/
theorem xzzSpectralCap_cubic_recurrence (s : ℕ) :
    xzzSpectralCap (s + 3) =
      (235 : ℝ) • xzzSpectralCap (s + 2) -
        (8156 : ℝ) • xzzSpectralCap (s + 1) +
          (70772 : ℝ) • xzzSpectralCap s := by
  have hv : (fun j : Fin 3 => xzzEigen j ^ (s + 3)) =
      (235 : ℝ) • (fun j => xzzEigen j ^ (s + 2)) -
        (8156 : ℝ) • (fun j => xzzEigen j ^ (s + 1)) +
          (70772 : ℝ) • (fun j => xzzEigen j ^ s) := by
    funext j
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul]
    exact xzzEigen_power_recurrence j s
  unfold xzzSpectralCap
  rw [hv]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul]

/-- The capped transfer vector, as real numbers. -/
def xzzCappedTransferReal (s : ℕ) : Fin 3 → ℝ :=
  fun k => (xzzCappedTransfer s k : ℝ)

/-- The real capped transfers satisfy the cubic recurrence. -/
theorem xzzCappedTransferReal_cubic_recurrence (s : ℕ) :
    xzzCappedTransferReal (s + 3) =
      (235 : ℝ) • xzzCappedTransferReal (s + 2) -
        (8156 : ℝ) • xzzCappedTransferReal (s + 1) +
          (70772 : ℝ) • xzzCappedTransferReal s := by
  funext k
  have h := congrFun (xzzCappedTransfer_cubic_recurrence s) k
  simp only [xzzCappedTransferReal, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

/-- The initial real capped transfers are the initial capped matrix. -/
theorem xzzCappedTransferReal_initial (time : Fin 3)
    (cap : Fin 3) :
    xzzCappedTransferReal time.val cap =
      xzzCappedInitialReal cap time := by
  have h0 : xzzCappedTransfer 0 = ![3, 5, 8] := by
    simpa using xzzCappedTransfer_initial 0
  have h1 : xzzCappedTransfer 1 = ![567, 866, 1272] := by
    simpa using xzzCappedTransfer_initial 1
  have h2 : xzzCappedTransfer 2 =
      ![110337, 166366, 242036] := by
    simpa using xzzCappedTransfer_initial 2
  fin_cases time <;> fin_cases cap <;>
    norm_num [xzzCappedTransferReal, xzzCappedInitialReal,
      h0, h1, h2]

/-- The spectral caps agree initially with the capped transfers. -/
theorem xzzSpectralCap_initial (time : Fin 3) :
    xzzSpectralCap time.val =
      xzzCappedTransferReal time.val := by
  funext cap
  calc
    xzzSpectralCap time.val cap =
        (xzzEigenCoordinateMatrix * xzzEigenVandermonde)
          cap time := by
      simp [xzzSpectralCap, xzzEigenVandermonde,
        Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.vandermonde_apply]
    _ = xzzCappedInitialReal cap time := by
      rw [xzzEigenCoordinateMatrix_mulV]
    _ = xzzCappedTransferReal time.val cap :=
      (xzzCappedTransferReal_initial time cap).symm

/-- Exact spectral formula for every rational cap value. The proof
uses the checked integer transfer recurrence and the first three
rows, with no explicit square-root eigenvectors. -/
theorem xzzCappedTransferReal_eq_spectral (s : ℕ) :
    xzzCappedTransferReal s = xzzSpectralCap s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      by_cases h0 : s = 0
      · subst s
        exact (xzzSpectralCap_initial 0).symm
      by_cases h1 : s = 1
      · subst s
        exact (xzzSpectralCap_initial 1).symm
      by_cases h2 : s = 2
      · subst s
        exact (xzzSpectralCap_initial 2).symm
      let n := s - 3
      have hs : n + 3 = s := by dsimp [n]; omega
      have hn0 : n < s := by dsimp [n]; omega
      have hn1 : n + 1 < s := by dsimp [n]; omega
      have hn2 : n + 2 < s := by dsimp [n]; omega
      calc
        xzzCappedTransferReal s =
            xzzCappedTransferReal (n + 3) := by rw [hs]
        _ = (235 : ℝ) • xzzCappedTransferReal (n + 2) -
              (8156 : ℝ) • xzzCappedTransferReal (n + 1) +
                (70772 : ℝ) • xzzCappedTransferReal n :=
          xzzCappedTransferReal_cubic_recurrence n
        _ = (235 : ℝ) • xzzSpectralCap (n + 2) -
              (8156 : ℝ) • xzzSpectralCap (n + 1) +
                (70772 : ℝ) • xzzSpectralCap n := by
          rw [ih _ hn2, ih _ hn1, ih _ hn0]
        _ = xzzSpectralCap (n + 3) :=
          (xzzSpectralCap_cubic_recurrence n).symm
        _ = xzzSpectralCap s := by rw [hs]

/-- The omitted `01` cap row, after zeroing unreachable boundary
states in the same way as the three displayed paper rows. -/
def xzzCapRow01 : Matrix (Fin 1) (Fin 16) ℚ :=
  !![0, 0, 0, 0, 0, 2, 1, 2,
     0, 1, 1, 1, 0, 2, 1, 2]

/-- The `(0,1)` entry of the capped transfer, as a rational number. -/
def xzzCappedTransfer01 (s : ℕ) : ℚ :=
  xzzCapRow01.mulVec (xzzTransferBoundary s) 0

/-- The `(0, 1)` capped transfers satisfy the order-four recurrence. -/
theorem xzzCappedTransfer01_recurrence (s : ℕ) :
    xzzCappedTransfer01 (s + 4) =
      235 * xzzCappedTransfer01 (s + 3) -
        8156 * xzzCappedTransfer01 (s + 2) +
          70772 * xzzCappedTransfer01 (s + 1) := by
  unfold xzzCappedTransfer01
  rw [xzzTransferBoundary_recurrence]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]

private theorem xzzCappedTransfer01_initial (s : Fin 4) :
    xzzCappedTransfer01 s.val = xzzCappedTransfer s.val 1 := by
  fin_cases s <;> decide +kernel

/-- Top and bottom terminal states have the same cap value for every
device-chain length. This is the algebraic reflection symmetry needed
by the six-state edge histogram. -/
theorem xzzCappedTransfer01_eq_10 (s : ℕ) :
    xzzCappedTransfer01 s = xzzCappedTransfer s 1 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      by_cases h0 : s = 0
      · subst s
        exact xzzCappedTransfer01_initial 0
      by_cases h1 : s = 1
      · subst s
        exact xzzCappedTransfer01_initial 1
      by_cases h2 : s = 2
      · subst s
        exact xzzCappedTransfer01_initial 2
      by_cases h3 : s = 3
      · subst s
        exact xzzCappedTransfer01_initial 3
      let n := s - 4
      have hs : n + 4 = s := by dsimp [n]; omega
      have hn1 : n + 1 < s := by dsimp [n]; omega
      have hn2 : n + 2 < s := by dsimp [n]; omega
      have hn3 : n + 3 < s := by dsimp [n]; omega
      calc
        xzzCappedTransfer01 s = xzzCappedTransfer01 (n + 4) := by
          rw [hs]
        _ = 235 * xzzCappedTransfer01 (n + 3) -
              8156 * xzzCappedTransfer01 (n + 2) +
                70772 * xzzCappedTransfer01 (n + 1) :=
          xzzCappedTransfer01_recurrence n
        _ = 235 * xzzCappedTransfer (n + 3) 1 -
              8156 * xzzCappedTransfer (n + 2) 1 +
                70772 * xzzCappedTransfer (n + 1) 1 := by
          rw [ih _ hn3, ih _ hn2, ih _ hn1]
        _ = xzzCappedTransfer (n + 4) 1 := by
          have h := congrFun (xzzCappedTransfer_recurrence n) 1
          simpa only [Pi.smul_apply, Pi.sub_apply,
            Pi.add_apply, smul_eq_mul] using h.symm
        _ = xzzCappedTransfer s 1 := by rw [hs]

end SymPlGH.XZZ
