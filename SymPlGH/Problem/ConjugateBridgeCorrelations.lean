module

public import SymPlGH.Problem.ConjugateBridgeFrame
public import SymPlGH.Problem.CubeIntervalEdgeLaw
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Edge and square correlations of a conjugate bridge

Compare the first two relevant coefficients of the squared bridge
interval identities. The first coefficient fixes the real edge
correlations. The second coefficient gives the square correlation
as twice the product of the two edge correlations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.Structures (NonnegativeClass)
open scoped BigOperators Classical

open _root_.Polynomial (C X)

variable {d : ℕ}

private abbrev truncationIdeal (m : ℕ) : Ideal (Polynomial ℂ) :=
  Ideal.span {X ^ (3 * m)}

private abbrev truncate (m : ℕ) := Ideal.Quotient.mk (truncationIdeal m)

private def taylorPolynomial (m : ℕ) (a b c : ℂ) : Polynomial ℂ :=
  C a + C b * X ^ m + C c * X ^ (2 * m)

private def BridgeTaylor (m : ℕ) (P : Polynomial ℂ) (a b c : ℂ) : Prop :=
  truncate m P = truncate m (taylorPolynomial m a b c)

private theorem bridgeTaylor_iff {m : ℕ} {P : Polynomial ℂ} {a b c : ℂ} :
    BridgeTaylor m P a b c ↔ X ^ (3 * m) ∣ P - taylorPolynomial m a b c := by
  rw [BridgeTaylor, Ideal.Quotient.eq, Ideal.mem_span_singleton]

private theorem BridgeTaylor.mul {m : ℕ} {P Q : Polynomial ℂ} {a b c u v w : ℂ}
    (left : BridgeTaylor m P a b c) (right : BridgeTaylor m Q u v w) :
    BridgeTaylor m (P * Q) (a * u) (a * v + b * u) (a * w + b * v + c * u) := by
  unfold BridgeTaylor at left right ⊢
  rw [map_mul, left, right]
  let z := truncate m X ^ m
  have cube : z ^ 3 = 0 := by
    unfold z
    rw [← pow_mul, ← map_pow, Nat.mul_comm m]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have fourth : z ^ 4 = 0 := by rw [pow_succ, cube, zero_mul]
  simp only [taylorPolynomial, show 2 * m = m * 2 by omega, pow_mul, map_add, map_mul, map_pow]
  change
    (truncate m (C a) + truncate m (C b) * z + truncate m (C c) * z ^ 2) *
      (truncate m (C u) + truncate m (C v) * z + truncate m (C w) * z ^ 2) = _
  linear_combination
    (truncate m (C b) * truncate m (C w) + truncate m (C c) * truncate m (C v)) * cube +
    (truncate m (C c) * truncate m (C w)) * fourth

private theorem BridgeTaylor.conj {m : ℕ} {P : Polynomial ℂ} {a b c : ℂ}
    (h : BridgeTaylor m P a b c) :
    BridgeTaylor m (P.map (starRingEnd ℂ)) (star a) (star b) (star c) := by
  obtain ⟨Q, hQ⟩ := bridgeTaylor_iff.mp h
  apply bridgeTaylor_iff.mpr
  refine ⟨Q.map (starRingEnd ℂ), ?_⟩
  have eq := congrArg (Polynomial.map (starRingEnd ℂ)) hQ
  simpa only [taylorPolynomial, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, starRingEnd_apply] using eq

private theorem BridgeTaylor.norm_square {m : ℕ} {P : Polynomial ℂ} {a b c : ℂ}
    (h : BridgeTaylor m P a b c) :
    BridgeTaylor m (complexPolynomialNormSquare P) (a * star a)
      (a * star b + b * star a) (a * star c + b * star b + c * star a) :=
  h.mul h.conj

private theorem BridgeTaylor.coeff {m k : ℕ} {P : Polynomial ℂ} {a b c : ℂ}
    (h : BridgeTaylor m P a b c) (within : k < 3 * m) :
    P.coeff k = (taylorPolynomial m a b c).coeff k := by
  have zero := Polynomial.X_pow_dvd_iff.mp (bridgeTaylor_iff.mp h) k within
  exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using zero)

private theorem BridgeTaylor.first {m : ℕ} (positive : 0 < m)
    {P : Polynomial ℂ} {a b c : ℂ} (h : BridgeTaylor m P a b c) :
    P.coeff m = b := by
  rw [h.coeff (by omega : m < 3 * m)]
  simp [taylorPolynomial, Polynomial.coeff_C, positive.ne',
    show m ≠ 2 * m by omega]

private theorem BridgeTaylor.second {m : ℕ} (positive : 0 < m)
    {P : Polynomial ℂ} {a b c : ℂ} (h : BridgeTaylor m P a b c) :
    P.coeff (2 * m) = c := by
  rw [h.coeff (by omega : 2 * m < 3 * m)]
  simp [taylorPolynomial, Polynomial.coeff_C, show 2 * m ≠ 0 by omega,
    show 2 * m ≠ m by omega]

private theorem bridgeRelativeNorm_ne_zero (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x y : Cube d) :
    bridgeRelativeNormPolynomial weights ω p x y ≠ 0 := by
  intro zero
  have coeff := congrArg (fun P : Polynomial ℂ => P.coeff 0) zero
  have card : ((cubeInterval x y).card : ℂ) ≠ 0 := by
    rw [cubeInterval_card]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hzero := mul_ne_zero card ((map_ne_zero (starRingEnd ℂ)).mpr card)
  exact hzero (by simpa only [bridgeRelativeNormPolynomial, complexPolynomialNormSquare,
    Polynomial.mul_coeff_zero, Polynomial.coeff_map,
    bridgeRelativePolynomial_constant weights positive ω p unit, Polynomial.coeff_zero] using coeff)

private theorem bridgeDiagonal_taylor (weights : Fin d → ℕ) (m : ℕ) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) :
    BridgeTaylor m (bridgeRelativeNormPolynomial weights ω p x x) 1 0 0 := by
  have h : BridgeTaylor m (bridgeRelativePolynomial weights ω p x x) 1 0 0 := by
    apply bridgeTaylor_iff.mpr
    simpa [bridgeIntervalPolynomial_diag weights ω p unit x, taylorPolynomial] using
      bridgeRelativePolynomial_sub_interval_dvd weights m least ω p x x
  simpa [bridgeRelativeNormPolynomial] using h.norm_square

private theorem bridgeEdge_taylor (weights : Fin d → ℕ) (m : ℕ) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (x : Cube d) (i : Fin d) (hi : weights i = m) :
    let b := 2 * ω i * (bridgeEdgeReal p x i : ℂ)
    BridgeTaylor m (bridgeRelativeNormPolynomial weights ω p x (cubeFlip x i))
      4 ((8 * (ω i).re * bridgeEdgeReal p x i : ℝ) : ℂ) (b * star b) := by
  let b := 2 * ω i * (bridgeEdgeReal p x i : ℂ)
  have h : BridgeTaylor m (bridgeRelativePolynomial weights ω p x (cubeFlip x i)) 2 b 0 := by
    apply bridgeTaylor_iff.mpr
    simpa [bridgeIntervalPolynomial_flip weights ω p unit x i, hi, taylorPolynomial, b,
      Polynomial.C_ofNat] using
      bridgeRelativePolynomial_sub_interval_dvd weights m least ω p x (cubeFlip x i)
  have first : 2 * star b + b * 2 = ((8 * (ω i).re * bridgeEdgeReal p x i : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [b, Complex.mul_re, Complex.mul_im] <;> ring
  change BridgeTaylor m (bridgeRelativeNormPolynomial weights ω p x (cubeFlip x i))
    4 ((8 * (ω i).re * bridgeEdgeReal p x i : ℝ) : ℂ) (b * star b)
  simpa only [bridgeRelativeNormPolynomial, star_ofNat, star_zero, mul_zero,
    zero_mul, add_zero, zero_add, show (2 : ℂ) * 2 = 4 by norm_num, first] using h.norm_square

private theorem bridgeEdge_constant_of_intervals (weights : Fin d → ℕ) (m : ℕ)
    (positive : 0 < m) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (i : Fin d) (hi : weights i = m) (realLive : (ω i).re ≠ 0) (x y : Cube d) :
    bridgeEdgeReal p x i = bridgeEdgeReal p y i := by
  let R := bridgeRelativeNormPolynomial weights ω p
  have eq := cubeEdgeQuotient_crossMul_of_intervals R (bridgeRelativeNormPolynomial_symm weights ω p)
    (bridgeRelativeNorm_ne_zero weights (fun j => positive.trans_le (least j)) ω p unit) interval x y i
  have edge (u : Cube d) := bridgeEdge_taylor weights m least ω p unit u i hi
  have diagonal := bridgeDiagonal_taylor weights m least ω p unit
  have left := (((edge x).mul (edge x)).mul ((diagonal y).mul (diagonal (cubeFlip y i)))).first positive
  have right := (((edge y).mul (edge y)).mul ((diagonal x).mul (diagonal (cubeFlip x i)))).first positive
  have coeff := left.symm.trans ((congrArg (fun Q : Polynomial ℂ => Q.coeff m)
    (by simpa only [pow_two] using eq)).trans right)
  have real := congrArg Complex.re coeff
  simp only [Complex.add_re, Complex.zero_re, Complex.one_re, Complex.ofReal_re,
    Complex.add_im, Complex.zero_im, Complex.one_im, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, show (4 : ℂ).re = 4 by rfl,
    show (4 : ℂ).im = 0 by rfl] at real
  have h : (ω i).re * bridgeEdgeReal p x i = (ω i).re * bridgeEdgeReal p y i := by linarith
  exact mul_left_cancel₀ realLive h

private theorem bridgeSquare_of_intervals (weights : Fin d → ℕ) (m : ℕ)
    (positive : 0 < m) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (x : Cube d) (i j : Fin d) (different : i ≠ j) (hi : weights i = m) (hj : weights j = m)
    (edgeI : ∀ s t, bridgeEdgeReal p s i = bridgeEdgeReal p t i)
    (edgeJ : ∀ s t, bridgeEdgeReal p s j = bridgeEdgeReal p t j)
    (realLive : (ω i * ω j).re ≠ 0) :
    bridgeSquareReal p x i j = 2 * bridgeEdgeReal p x i * bridgeEdgeReal p x j := by
  let xi := cubeFlip x i
  let y := cubeFlip xi j
  let R := bridgeRelativePolynomial weights ω p
  let a := ω i * (bridgeEdgeReal p x i : ℂ)
  let b := ω j * (bridgeEdgeReal p x j : ℂ)
  let c := ω i * ω j * (bridgeSquareReal p x i j : ℂ)
  have tSquare : BridgeTaylor m (R x y) 4 (4 * (a + b)) (2 * c) := by
    apply bridgeTaylor_iff.mpr
    rw [show taylorPolynomial m 4 (4 * (a + b)) (2 * c) =
        bridgeIntervalPolynomial weights ω p x y by
      rw [bridgeIntervalPolynomial_twoFlips weights ω p unit x i j different,
        hi, hj, ← two_mul, edgeI (cubeFlip x j) x, edgeJ xi x]
      dsimp only [taylorPolynomial, a, b, c, y, xi]
      simp only [Complex.ofReal_add, left_distrib, map_add, map_mul, map_ofNat]
      ring]
    exact bridgeRelativePolynomial_sub_interval_dvd weights m least ω p x y
  have tDiag : BridgeTaylor m (R xi xi) 1 0 0 := by
    apply bridgeTaylor_iff.mpr
    simpa [R, taylorPolynomial, bridgeIntervalPolynomial_diag weights ω p unit xi] using
      bridgeRelativePolynomial_sub_interval_dvd weights m least ω p xi xi
  have tEdgeI : BridgeTaylor m (R x xi) 2 (2 * a) 0 := by
    apply bridgeTaylor_iff.mpr
    simpa [R, taylorPolynomial, bridgeIntervalPolynomial_flip weights ω p unit x i, a,
      ← mul_assoc, hi, xi, Polynomial.C_ofNat] using
      bridgeRelativePolynomial_sub_interval_dvd weights m least ω p x xi
  have tEdgeJ : BridgeTaylor m (R xi y) 2 (2 * b) 0 := by
    apply bridgeTaylor_iff.mpr
    simpa [R, taylorPolynomial, bridgeIntervalPolynomial_flip weights ω p unit xi j, b,
      ← mul_assoc, hj, edgeJ xi x, y, Polynomial.C_ofNat] using
      bridgeRelativePolynomial_sub_interval_dvd weights m least ω p xi y
  have equation := interval x xi y (cubeWithin_twoFlips x i j different)
  have squared := (tSquare.mul tDiag).norm_square
  have edges := (tEdgeI.mul tEdgeJ).norm_square
  unfold bridgeRelativeNormPolynomial at equation
  have split (P Q : Polynomial ℂ) : complexPolynomialNormSquare (P * Q) =
      complexPolynomialNormSquare P * complexPolynomialNormSquare Q := by
    simp only [complexPolynomialNormSquare, Polynomial.map_mul]
    ring
  rw [← split, ← split] at equation
  have comparison := (squared.second positive).symm.trans
    ((congrArg (fun Q : Polynomial ℂ => Q.coeff (2 * m)) equation.symm).trans (edges.second positive))
  have small : c + star c = 2 * (a * b + star (a * b)) := by
    simp only [star_add, star_mul, star_ofNat, mul_zero, zero_mul,
      add_zero, zero_add, mul_one] at comparison ⊢
    linear_combination comparison / 8
  have real := congrArg Complex.re small
  have core : c.re = 2 * (a * b).re := by
    simp only [Complex.star_def, Complex.conj_re, Complex.add_re, Complex.mul_re,
      show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul, sub_zero] at real ⊢
    linarith
  have first : c.re = (ω i * ω j).re * bridgeSquareReal p x i j := by
    simp [c, Complex.mul_re]
  have second : (a * b).re =
      (ω i * ω j).re * bridgeEdgeReal p x i * bridgeEdgeReal p x j := by
    dsimp only [a, b]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [first, second] at core
  apply mul_left_cancel₀ realLive
  linear_combination core

/-- The interval identities impose the edge and square equations on
the least-weight coordinates. The nonzero real parts specify when
these coefficients recover the correlations. -/
theorem bridgeCorrelations_of_intervals (weights : Fin d → ℕ) (m : ℕ)
    (positive : 0 < m) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (edgeRealLive : ∀ i, weights i = m → (ω i).re ≠ 0)
    (squareRealLive : ∀ i j, i ≠ j → weights i = m → weights j = m →
      (ω i * ω j).re ≠ 0)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z) :
    (∀ i, weights i = m → ∀ x y, bridgeEdgeReal p x i = bridgeEdgeReal p y i) ∧
      (∀ i j, i ≠ j → weights i = m → weights j = m → ∀ x,
        bridgeSquareReal p x i j = 2 * bridgeEdgeReal p x i * bridgeEdgeReal p x j) := by
  have edge (i : Fin d) (hi : weights i = m) := bridgeEdge_constant_of_intervals weights m
    positive least ω p unit interval i hi (edgeRealLive i hi)
  refine ⟨edge, fun i j ne hi hj x => ?_⟩
  exact bridgeSquare_of_intervals weights m positive least ω p unit interval x i j ne hi hj
    (edge i hi) (edge j hj) (squareRealLive i j ne hi hj)

/-- A class of least-weight coordinates with a common adjacency
eigenvalue has a fixed sign at each coordinate. -/
theorem bridgeFlip_sign_of_intervals (weights : Fin d → ℕ) (m : ℕ)
    (positive : 0 < m) (least : ∀ j, m ≤ weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (edgeRealLive : ∀ i, weights i = m → (ω i).re ≠ 0)
    (squareRealLive : ∀ i j, i ≠ j → weights i = m → weights j = m →
      (ω i * ω j).re ≠ 0)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (S : Finset (Fin d)) (inGroup : ∀ i ∈ S, weights i = m)
    (value : ℂ) (level : ∀ x, (∑ j ∈ S, p (cubeFlip x j)) = value * p x) :
    ∀ i ∈ S, ∃ sign : ℂ, (sign = 1 ∨ sign = -1) ∧ ∀ x, p (cubeFlip x i) = sign * p x := by
  let Cset := (Finset.univ.filter (fun i => weights i = m))
  have member (i : Fin d) : i ∈ Cset ↔ weights i = m := by simp [Cset]
  obtain ⟨edge, square⟩ := bridgeCorrelations_of_intervals weights m positive least ω p unit
    edgeRealLive squareRealLive interval
  exact bridgeFlipRatio_sign_of_classEquation p unit Cset S
    (fun i hi => (member i).mpr (inGroup i hi))
    (fun i hi => edge i ((member i).mp hi))
    (fun i hi j hj ne => square i j ne ((member i).mp hi) ((member j).mp hj)) value level

end SymPlGH.TwoSorted
