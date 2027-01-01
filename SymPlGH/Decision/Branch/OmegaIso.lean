module

public import SymPlGH.Decision.RealTest.Witness
public import SymPlGH.Algorithm.Language.IntPrimrec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Isolating descriptions of a root of unity

Lemma 45.1 and Theorem 45.2 (the candidates of the bounded reduction use
`ω = exp(2πi/N)`). For `N ≥ 16` the real and imaginary parts of `ω` are described by the Chebyshev
polynomials: `cos (2π/N)` is the only root of `T_N - 1` in `(1 - 20/N², 1 - 17/N²)` and
`sin (2π/N) = cos (π/2 - 2π/N)` the only root of `T_{4N} - 1` in `(5/N, 7/N)` (`omegaIsos_describe`).
The roots of `T_m - 1` in `(-1, 1)` are the `cos (2πk/m)` (`T_real_cos`, `cos_eq_one_iff`); the
intervals separate the neighbouring roots by the Taylor bounds of `cos`, `sin` and `3.14 < π < 3.15`.
The descriptions are computed (`omegaIsos_computable`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.RealTest Polynomial Real

/-! ### Chebyshev coefficient lists -/

/-- Difference of integer coefficient lists. -/
def zsubL (a b : List ℤ) : List ℤ := (List.range (max a.length b.length)).map fun i => a.getD i 0 - b.getD i 0

/-- One step of the Chebyshev recurrence on pairs `(T_n, T_{n+1})`. -/
def chebStep (p : List ℤ × List ℤ) : List ℤ × List ℤ := (p.2, zsubL (0 :: p.2.map (2 * ·)) p.1)

/-- The coefficient lists of `T_n` and `T_{n+1}`. -/
def chebPair (n : ℕ) : List ℤ × List ℤ := Nat.rec ([1], [0, 1]) (fun _ p => chebStep p) n

/-- The coefficient list of `T_n - 1`. -/
def chebM1 (n : ℕ) : List ℤ := zsubL (chebPair n).1 [1]

/-- The entries of the difference of integer lists are the differences of entries. -/
theorem getD_zsubL (a b : List ℤ) (i : ℕ) : (zsubL a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  by_cases hi : i < max a.length b.length
  · rw [zsubL, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simp [zsubL]; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    rfl

/-- Casting entries to reals commutes with lookup. -/
theorem getD_map_cast (l : List ℤ) (i : ℕ) : (l.map (Int.cast : ℤ → ℝ)).getD i 0 = (l.getD i 0 : ℝ) := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, List.getD_map]

/-- The real polynomial of a difference of integer lists is the difference of the polynomials. -/
theorem toPoly_cast_zsubL (a b : List ℤ) :
    toPoly ((zsubL a b).map (Int.cast : ℤ → ℝ)) = toPoly (a.map Int.cast) - toPoly (b.map Int.cast) := by
  ext i
  rw [coeff_sub, coeff_toPoly, coeff_toPoly, coeff_toPoly, getD_map_cast, getD_map_cast, getD_map_cast,
    getD_zsubL, Int.cast_sub]

/-- Prepending `0` multiplies the real polynomial by `X`. -/
theorem toPoly_cast_cons_zero (l : List ℤ) :
    toPoly ((0 :: l).map (Int.cast : ℤ → ℝ)) = X * toPoly (l.map Int.cast) := by
  simp

/-- Doubling the entries doubles the real polynomial. -/
theorem toPoly_cast_two_mul (l : List ℤ) :
    toPoly ((l.map (2 * ·)).map (Int.cast : ℤ → ℝ)) = 2 * toPoly (l.map Int.cast) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, toPoly_cons, Int.cast_mul, Int.cast_ofNat] at ih ⊢
    rw [ih, C_mul]
    simp only [map_ofNat]
    ring

/-- The integer lists `chebPair n` are the coefficient lists of the Chebyshev polynomials of
    degrees `n` and `n + 1`. -/
theorem chebPair_spec (n : ℕ) :
    toPoly ((chebPair n).1.map (Int.cast : ℤ → ℝ)) = Chebyshev.T ℝ n ∧
      toPoly ((chebPair n).2.map (Int.cast : ℤ → ℝ)) = Chebyshev.T ℝ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [chebPair, Chebyshev.T_zero], ?_⟩
    simp [chebPair, Chebyshev.T_one]
  | succ n ih =>
    refine ⟨by simpa [chebPair, chebStep] using ih.2, ?_⟩
    show toPoly ((zsubL (0 :: (chebPair n).2.map (2 * ·)) (chebPair n).1).map (Int.cast : ℤ → ℝ)) = _
    rw [toPoly_cast_zsubL, toPoly_cast_cons_zero, toPoly_cast_two_mul, ih.1, ih.2]
    have := Chebyshev.T_add_two ℝ (n : ℤ)
    push_cast at this ⊢
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, this]
    ring

/-- The integer list `chebM1 n` evaluates to `T_n(x) - 1`. -/
theorem evalZ_chebM1 (n : ℕ) (x : ℝ) : evalZ (chebM1 n) x = (Chebyshev.T ℝ n).eval x - 1 := by
  rw [evalZ, chebM1, toPoly_cast_zsubL, (chebPair_spec n).1]
  simp

/-- `T_n (cos θ) - 1`. -/
theorem evalZ_chebM1_cos (n : ℕ) (θ : ℝ) : evalZ (chebM1 n) (cos θ) = cos (n * θ) - 1 := by
  rw [evalZ_chebM1, Chebyshev.T_real_cos]
  simp

/-! ### Bounds -/

/-- For `0 ≤ x ≤ 1`, `cos x ≤ 1 - 0.44 x²`. -/
theorem cos_le_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cos x ≤ 1 - 0.44 * x ^ 2 := by
  have h := (abs_le.1 (Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at h
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  nlinarith

/-- For `0 ≤ x ≤ 1/2`, `sin x ≥ 0.95 x`. -/
theorem sin_ge_lin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 0.95 * x ≤ sin x := by
  have h := (abs_le.1 (Real.sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg h0]; linarith))).1
  rw [abs_of_nonneg h0] at h
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hx3 : x ^ 3 ≤ x / 4 := by nlinarith
  have hx5 : x ^ 5 ≤ x / 16 := by nlinarith [pow_nonneg h0 3]
  nlinarith

section Bounds

variable {n : ℝ} (hn : 16 ≤ n)
include hn

/-- Bounds on `k π / n` from `3.14 < π < 3.15`, for `n ≥ 16`. -/
theorem omegaAngle_bounds (k : ℝ) (hk : 0 < k) :
    k * 3.14 / n < k * π / n ∧ k * π / n < k * 3.15 / n ∧ k * π / n ≤ k * 3.15 / 16 := by
  have hp := pi_lt_d2
  have hp' := pi_gt_d2
  have hn0 : 0 < n := by linarith
  refine ⟨div_lt_div_of_pos_right (by nlinarith) hn0, div_lt_div_of_pos_right (by nlinarith) hn0,
    le_trans (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn)⟩

/-- For `n ≥ 16`, `cos(2π/n) > 1 - 20/n²`. -/
theorem cos_lower_bound : 1 - 20 / n ^ 2 < cos (2 * π / n) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨-, h2, -⟩ := omegaAngle_bounds hn 2 (by norm_num)
  refine lt_of_lt_of_le ?_ one_sub_sq_div_two_le_cos
  have hp : 0 < 2 * π / n := by have := pi_pos; positivity
  have : (2 * π / n) ^ 2 < (2 * 3.15 / n) ^ 2 := by gcongr
  have e : (2 * 3.15 / n) ^ 2 = 39.69 / n ^ 2 := by ring
  have : 39.69 / n ^ 2 < 40 / n ^ 2 := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have : (40 / n ^ 2) / 2 = 20 / n ^ 2 := by ring
  linarith

/-- An upper bound on `cos(kπ/n)` of the form `1 - m/n²`. -/
theorem cos_upper_gen (k m : ℝ) (hk : 0 < k) (hk5 : k * 3.15 / 16 ≤ 1) (hm : m < 0.44 * (k * 3.14) ^ 2) :
    cos (k * π / n) < 1 - m / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  obtain ⟨h1, -, h3⟩ := omegaAngle_bounds hn k hk
  have hp : 0 < k * π / n := by have := pi_pos; positivity
  refine lt_of_le_of_lt (cos_le_quad hp.le (le_trans h3 hk5)) ?_
  have hsq : (k * 3.14 / n) ^ 2 < (k * π / n) ^ 2 := by gcongr
  have e : (k * 3.14 / n) ^ 2 = (k * 3.14) ^ 2 / n ^ 2 := by ring
  have : m / n ^ 2 < 0.44 * ((k * 3.14) ^ 2 / n ^ 2) := by
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hm (by positivity)
  nlinarith

/-- For `n ≥ 16`, `cos(2π/n) < 1 - 17/n²`. -/
theorem cos_upper_bound : cos (2 * π / n) < 1 - 17 / n ^ 2 :=
  cos_upper_gen hn 2 17 (by norm_num) (by norm_num) (by norm_num)

/-- For `n ≥ 16`, `cos(4π/n) < 1 - 20/n²`. -/
theorem cos_double_bound : cos (4 * π / n) < 1 - 20 / n ^ 2 :=
  cos_upper_gen hn 4 20 (by norm_num) (by norm_num) (by norm_num)

/-- A lower bound on `sin(kπ/n)` of the form `m/n`. -/
theorem sin_lower_gen (k m : ℝ) (hk : 0 < k) (hk5 : k * 3.15 / 16 ≤ 1 / 2) (hm : m < 0.95 * (k * 3.14)) :
    m / n < sin (k * π / n) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨h1, -, h3⟩ := omegaAngle_bounds hn k hk
  have hp : 0 < k * π / n := by have := pi_pos; positivity
  refine lt_of_lt_of_le ?_ (sin_ge_lin hp.le (le_trans h3 hk5))
  have : m / n < 0.95 * (k * 3.14 / n) := by rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hm hn0
  nlinarith

/-- An upper bound on `sin(kπ/n)` of the form `m/n`. -/
theorem sin_upper_gen (k m : ℝ) (hk : 0 < k) (hm : k * 3.15 ≤ m) : sin (k * π / n) < m / n := by
  have hn0 : 0 < n := by linarith
  obtain ⟨-, h2, -⟩ := omegaAngle_bounds hn k hk
  have hp : 0 < k * π / n := by have := pi_pos; positivity
  exact lt_of_lt_of_le (sin_lt hp) (le_trans h2.le (div_le_div_of_nonneg_right hm hn0.le))

end Bounds

/-! ### The descriptions -/

/-- The description of `cos (2π/N)`: `T_N - 1` on `(1 - 20/N², 1 - 17/N²)`. -/
def cosIso (N : ℕ) : Iso := (chebM1 N, ((N : ℤ) ^ 2 - 20, N ^ 2), ((N : ℤ) ^ 2 - 17, N ^ 2))

/-- The description of `sin (2π/N)`: `T_{4N} - 1` on `(5/N, 7/N)`. -/
def sinIso (N : ℕ) : Iso := (chebM1 (4 * N), (5, N), (7, N))

/-- **The descriptions of the real and imaginary parts of `exp(2πi/N)`.** -/
def omegaIsos (N : ℕ) : Iso × Iso := (cosIso N, sinIso N)

/-- A real lies in the isolating interval of `cosIso N` exactly when it lies strictly between `1 -
    20/N²` and `1 - 17/N²`. -/
theorem inIso_cosIso {N : ℕ} (hN : 0 < N) (x : ℝ) :
    InIso (cosIso N) x ↔ 1 - 20 / (N : ℝ) ^ 2 < x ∧ x < 1 - 17 / (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have e1 : (1 : ℝ) - 20 / (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 - 20) / (N : ℝ) ^ 2 := by field_simp
  have e2 : (1 : ℝ) - 17 / (N : ℝ) ^ 2 = ((N : ℝ) ^ 2 - 17) / (N : ℝ) ^ 2 := by field_simp
  simp only [InIso, cosIso]
  push_cast
  rw [e1, e2, div_lt_iff₀ hN', lt_div_iff₀ hN']
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- A real lies in the isolating interval of `sinIso N` exactly when it lies strictly between `5/N`
    and `7/N`. -/
theorem inIso_sinIso {N : ℕ} (hN : 0 < N) (x : ℝ) :
    InIso (sinIso N) x ↔ 5 / (N : ℝ) < x ∧ x < 7 / (N : ℝ) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by positivity
  simp only [InIso, sinIso]
  push_cast
  rw [div_lt_iff₀ hN', lt_div_iff₀ hN']
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- For `N ≥ 16`, `cosIso N` describes `cos(2π/N)`. -/
theorem cosIso_describes {N : ℕ} (hN : 16 ≤ N) : Describes (cosIso N) (cos (2 * π / N)) := by
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < N := by omega
  have hn0 : (0 : ℝ) < N := by positivity
  have hb1 := cos_lower_bound hn
  have hb2 := cos_upper_bound hn
  have hb3 := cos_double_bound hn
  have h20 : 20 / (N : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  refine ⟨?_, (inIso_cosIso hN0 _).2 ⟨hb1, hb2⟩, fun z hz hzI => ?_⟩
  · simp only [cosIso]
    rw [evalZ_chebM1_cos, mul_div_cancel₀ _ hn0.ne', cos_two_pi, sub_self]
  · obtain ⟨hz1, hz2⟩ := (inIso_cosIso hN0 z).1 hzI
    have hz0 : 0 < z := by linarith
    have hz1' : z < 1 := by have : (0 : ℝ) < 17 / (N : ℝ) ^ 2 := by positivity
                            linarith
    set φ := arccos z with hφ
    have hcos : cos φ = z := cos_arccos (by linarith) hz1'.le
    have hφ0 : 0 < φ := arccos_pos.2 hz1'
    have hφπ : φ ≤ π := arccos_le_pi z
    simp only [cosIso] at hz
    rw [← hcos, evalZ_chebM1_cos, sub_eq_zero, cos_eq_one_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hk0 : 0 < k := by
      have : (0 : ℝ) < k * (2 * π) := by rw [hk]; positivity
      have := pos_of_mul_pos_left this (by positivity)
      exact_mod_cast this
    have hφk : φ = k * (2 * π) / N := by rw [hk]; field_simp
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h1 | h2
    · rw [← hcos, hφk, h1]; push_cast; ring_nf
    · exfalso
      have hle : 4 * π / N ≤ φ := by
        rw [hφk, div_le_div_iff_of_pos_right hn0]
        have : (2 : ℝ) ≤ k := by exact_mod_cast h2
        nlinarith [pi_pos]
      have := cos_le_cos_of_nonneg_of_le_pi (by positivity) hφπ hle
      linarith

/-- For `N ≥ 16`, `sinIso N` describes `sin(2π/N)`. -/
theorem sinIso_describes {N : ℕ} (hN : 16 ≤ N) : Describes (sinIso N) (sin (2 * π / N)) := by
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < N := by omega
  have hn0 : (0 : ℝ) < N := by positivity
  have hl : 5 / (N : ℝ) < sin (2 * π / N) := sin_lower_gen hn 2 5 (by norm_num) (by norm_num) (by norm_num)
  have hu : sin (2 * π / N) < 7 / (N : ℝ) := sin_upper_gen hn 2 7 (by norm_num) (by norm_num)
  refine ⟨?_, (inIso_sinIso hN0 _).2 ⟨hl, hu⟩, fun z hz hzI => ?_⟩
  · simp only [sinIso]
    rw [← cos_pi_div_two_sub, evalZ_chebM1_cos, sub_eq_zero, cos_eq_one_iff]
    refine ⟨(N : ℤ) - 4, ?_⟩
    push_cast
    field_simp
    ring
  · obtain ⟨hz1, hz2⟩ := (inIso_sinIso hN0 z).1 hzI
    have hz0 : 0 < z := lt_trans (by positivity) hz1
    have hz1' : z < 1 := lt_trans hz2 (by rw [div_lt_one hn0]; linarith)
    set φ := arccos z with hφ
    have hcos : cos φ = z := cos_arccos (by linarith) hz1'.le
    have hφ0 : 0 ≤ φ := arccos_nonneg z
    have hφπ : φ ≤ π := arccos_le_pi z
    simp only [sinIso] at hz
    rw [← hcos, evalZ_chebM1_cos, sub_eq_zero, cos_eq_one_iff] at hz
    obtain ⟨k, hk⟩ := hz
    push_cast at hk
    have hφk : φ = k * π / (2 * N) := by
      have : (4 * N : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rcases (show (N : ℤ) - 3 ≤ k ∨ k ≤ (N : ℤ) - 5 ∨ k = (N : ℤ) - 4 by omega) with h3 | h5 | h4
    · exfalso
      have hle : π / 2 - 3 / 2 * π / N ≤ φ := by
        rw [hφk]
        have : (N : ℝ) - 3 ≤ k := by exact_mod_cast h3
        rw [show π / 2 - 3 / 2 * π / N = ((N : ℝ) - 3) * π / (2 * N) by field_simp]
        exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) (by positivity)
      have hψ : 0 ≤ π / 2 - 3 / 2 * π / N := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
      have := cos_le_cos_of_nonneg_of_le_pi hψ hφπ hle
      rw [cos_pi_div_two_sub] at this
      have hs := sin_upper_gen hn (3 / 2) 5 (by norm_num) (by norm_num)
      linarith
    · exfalso
      have hle : φ ≤ π / 2 - 5 / 2 * π / N := by
        rw [hφk]
        have : (k : ℝ) ≤ (N : ℝ) - 5 := by exact_mod_cast h5
        rw [show π / 2 - 5 / 2 * π / N = ((N : ℝ) - 5) * π / (2 * N) by field_simp]
        exact div_le_div_of_nonneg_right (by nlinarith [pi_pos]) (by positivity)
      have hψ : π / 2 - 5 / 2 * π / N ≤ π := by
        have : 0 ≤ 5 / 2 * π / N := by positivity
        linarith [pi_pos]
      have := cos_le_cos_of_nonneg_of_le_pi hφ0 hψ hle
      rw [cos_pi_div_two_sub] at this
      have hs := sin_lower_gen hn (5 / 2) 7 (by norm_num) (by norm_num) (by norm_num)
      linarith
    · rw [← hcos, hφk, h4, ← cos_pi_div_two_sub]
      congr 1
      push_cast
      field_simp
      ring

/-- For `N ≥ 16`, the two isolating descriptions `omegaIsos N` describe `cos(2π/N)` and
    `sin(2π/N)`, the real and imaginary parts of `exp(2πi/N)`. -/
theorem omegaIsos_describe {N : ℕ} (hN : 16 ≤ N) :
    Describes (omegaIsos N).1 (cos (2 * π / N)) ∧ Describes (omegaIsos N).2 (sin (2 * π / N)) :=
  ⟨cosIso_describes hN, sinIso_describes hN⟩

/-! ### Computability -/

section Prim

open Primrec

/-- The function `zsubL` is primitive recursive. -/
theorem zsubL_primrec : Primrec₂ zsubL := by
  have hf : Primrec fun p : List ℤ × List ℤ => List.range (max p.1.length p.2.length) :=
    list_range.comp (nat_max.comp (list_length.comp fst) (list_length.comp snd))
  have hg : Primrec₂ fun (p : List ℤ × List ℤ) (i : ℕ) => p.1.getD i 0 - p.2.getD i 0 :=
    (SymPlGH.Algorithm.Language.intSub_primrec.comp ((list_getD 0).comp (fst.comp fst) snd) ((list_getD 0).comp (snd.comp fst) snd)).to₂
  exact (list_map hf hg).to₂.of_eq fun a b => rfl

/-- The function `chebStep` is primitive recursive. -/
theorem chebStep_primrec : Primrec chebStep := by
  have hm : Primrec fun p : List ℤ × List ℤ => p.2.map (2 * ·) :=
    list_map snd ((intMul_primrec.comp (const (2 : ℤ)) snd).to₂)
  exact (pair snd (zsubL_primrec.comp (list_cons.comp (const (0 : ℤ)) hm) fst)).of_eq fun p => rfl

/-- The function `chebPair` is primitive recursive. -/
theorem chebPair_primrec : Primrec chebPair :=
  (nat_rec₁ (([1], [0, 1]) : List ℤ × List ℤ) (chebStep_primrec.comp snd).to₂).of_eq fun _ => rfl

/-- The function `chebM1` is primitive recursive. -/
theorem chebM1_primrec : Primrec chebM1 :=
  (zsubL_primrec.comp (fst.comp chebPair_primrec) (const [1])).of_eq fun _ => rfl

/-- The function `omegaIsos` is primitive recursive. -/
theorem omegaIsos_primrec : Primrec omegaIsos := by
  have sq : Primrec fun N : ℕ => (N : ℤ) ^ 2 :=
    (intNatCast_primrec.comp (nat_mul.comp Primrec.id Primrec.id)).of_eq fun N => by simp only [id]; push_cast; ring
  have sqn : Primrec fun N : ℕ => N ^ 2 := (nat_mul.comp Primrec.id Primrec.id).of_eq fun N => by simp only [id]; ring
  have hc : Primrec cosIso :=
    (pair chebM1_primrec (pair (pair (SymPlGH.Algorithm.Language.intSub_primrec.comp sq (const 20)) sqn)
      (pair (SymPlGH.Algorithm.Language.intSub_primrec.comp sq (const 17)) sqn))).of_eq fun N => rfl
  have hs : Primrec sinIso :=
    (pair (chebM1_primrec.comp (nat_mul.comp (const 4) Primrec.id))
      (pair (pair (const (5 : ℤ)) Primrec.id) (pair (const (7 : ℤ)) Primrec.id))).of_eq fun N => rfl
  exact (pair hc hs).of_eq fun N => rfl

/-- **The descriptions of `exp(2πi/N)` are computed.** -/
theorem omegaIsos_computable : Computable omegaIsos := omegaIsos_primrec.to_comp

end Prim

end SymPlGH.Decision.Branch
