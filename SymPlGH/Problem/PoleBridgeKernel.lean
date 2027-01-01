module

public import SymPlGH.Problem.PoleLevelSeparation
public import Mathlib.Basic.Complex.BigOperators

/-!
# The bridge kernel on the positive support

The two private row colours carry the same unary power. The
squared magnitude of the four-row contraction expands as a Gram
of vectors indexed by pairs of pole colours. At a regular power,
equal rows of this kernel must lie at one weight level.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix ComplexConjugate

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The four-row term at one pole. -/
def poleQuartic (A : Matrix X Y ℂ) (x y z t : X) : ℂ :=
  ∑ a, A x a * conj (A y a) * A z a * conj (A t a)

/-- The real interaction from the two poles and the two weighted
private row vertices. Its row index is the positive support. -/
def poleBridgeKernel (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) : Matrix X X ℝ :=
  fun x y => ∑ zt : X × X,
    (w zt.1) ^ k * (w zt.2) ^ k * Complex.normSq (poleQuartic A x y zt.1 zt.2)

def rowPairPhase (A : Matrix X Y ℂ) (x : X) (p : Y × Y) : ℂ :=
  A x p.1 * conj (A x p.2)

/-- The Gram vectors of the bridge kernel. -/
def poleBridgeVector (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) (x : X) (p : Y × Y) : ℂ :=
  rowPairPhase A x p * polePowerGram A w k p.1 p.2

private theorem normSq_sum_coe (f : Y → ℂ) :
    (Complex.normSq (∑ a, f a) : ℂ) = ∑ p : Y × Y, f p.1 * conj (f p.2) := by
  rw [← Complex.mul_conj, map_sum, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- The real bridge interaction embeds as the sesquilinear Gram of
the two pole vectors. -/
theorem poleBridgeKernel_coe_eq
    (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) (x y : X) :
    (poleBridgeKernel A w k x y : ℂ) =
      ∑ p : Y × Y, poleBridgeVector A w k x p * conj (poleBridgeVector A w k y p) := by
  let c (z : X) (p : Y × Y) := (w z : ℂ) ^ k * (conj (A z p.1) * A z p.2)
  let r (p : Y × Y) := rowPairPhase A x p * conj (rowPairPhase A y p)
  let term (zt : X × X) (p : Y × Y) := r p * (conj (c zt.1 p) * c zt.2 p)
  unfold poleBridgeKernel
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ zt : X × X, ∑ p : Y × Y, term zt p := by
      apply Finset.sum_congr rfl
      intro zt _
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
        poleQuartic, normSq_sum_coe, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [term, r, rowPairPhase, c, map_mul, map_pow, Complex.conj_ofReal,
        Complex.conj_conj]
      ac_rfl
    _ = ∑ p : Y × Y, ∑ zt : X × X, term zt p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hp : polePowerGram A w k p.1 p.2 = ∑ z, c z p := by
        simp only [polePowerGram, c, Complex.star_def]
      calc
        (∑ zt : X × X, term zt p) =
            r p * ((∑ z, conj (c z p)) * ∑ t, c t p) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rfl
        _ = _ := by
          rw [← map_sum]
          simp only [poleBridgeVector, r, hp, map_mul]
          ac_rfl

private theorem mul_conj_one
    (a : ℂ) (flat : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, flat, one_pow, Complex.ofReal_one]

/-- The pole bridge kernel is symmetric. -/
theorem poleBridgeKernel_symmetric (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) (x y : X) :
    poleBridgeKernel A w k x y = poleBridgeKernel A w k y x := by
  apply Complex.ofReal_inj.mp
  have h := congrArg (starRingEnd ℂ) (poleBridgeKernel_coe_eq A w k x y)
  rw [poleBridgeKernel_coe_eq A w k y x]
  rw [Complex.conj_ofReal] at h
  simp only [map_sum, map_mul, Complex.conj_conj] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

omit [Fintype X] in
private theorem poleQuartic_diagonal
    (A : Matrix X Y ℂ) (flat : ∀ i j, ‖A i j‖ = 1) (x z t : X) :
    poleQuartic A x x z t = ∑ a, A z a * conj (A t a) := by
  unfold poleQuartic
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_conj_one _ (flat x a), one_mul]

omit [Fintype X] in
private theorem poleQuartic_return
    (A : Matrix X Y ℂ) (flat : ∀ i j, ‖A i j‖ = 1) (x y : X) :
    poleQuartic A x y y x = (Fintype.card Y : ℂ) := by
  unfold poleQuartic
  have h (a : Y) : A x a * conj (A y a) * A y a * conj (A x a) = 1 := by
    calc
      _ = (A x a * conj (A x a)) * (A y a * conj (A y a)) := by ac_rfl
      _ = _ := by simp only [mul_conj_one _ (flat x a), mul_conj_one _ (flat y a), one_mul]
  simp [h]

/-- For a matrix with entries of modulus one, the pole bridge kernel has constant diagonal. -/
theorem poleBridgeKernel_diagonal_constant
    (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ)
    (flat : ∀ i j, ‖A i j‖ = 1) (x y : X) :
    poleBridgeKernel A w k x x = poleBridgeKernel A w k y y := by
  simp only [poleBridgeKernel, poleQuartic_diagonal A flat]

/-- For a matrix with entries of modulus one and positive weights, the pole bridge kernel is
    positive. -/
theorem poleBridgeKernel_positive [Nonempty Y]
    (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ)
    (flat : ∀ i j, ‖A i j‖ = 1) (positive : ∀ i, 0 < w i) (x y : X) :
    0 < poleBridgeKernel A w k x y := by
  unfold poleBridgeKernel
  apply Finset.sum_pos'
  · intro zt _
    exact mul_nonneg (mul_nonneg (pow_nonneg (positive zt.1).le _)
      (pow_nonneg (positive zt.2).le _)) (Complex.normSq_nonneg _)
  · refine ⟨(y, x), Finset.mem_univ _, ?_⟩
    rw [poleQuartic_return A flat]
    exact mul_pos (mul_pos (pow_pos (positive y) _) (pow_pos (positive x) _))
      (Complex.normSq_pos.mpr (by exact_mod_cast (Fintype.card_pos (α := Y)).ne'))

private theorem poleBridgeKernel_rows_eq_vectors
    (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) (x y : X)
    (equal : ∀ z, poleBridgeKernel A w k x z = poleBridgeKernel A w k y z) :
    poleBridgeVector A w k x = poleBridgeVector A w k y := by
  let F := poleBridgeVector A w k x
  let G := poleBridgeVector A w k y
  have sumZeroC : ((∑ p : Y × Y, Complex.normSq (F p - G p) : ℝ) : ℂ) = 0 := by
    calc
      _ = (poleBridgeKernel A w k x x : ℂ) - (poleBridgeKernel A w k x y : ℂ) -
          (poleBridgeKernel A w k y x : ℂ) + (poleBridgeKernel A w k y y : ℂ) := by
        rw [Complex.ofReal_sum]
        simp only [poleBridgeKernel_coe_eq, ← Complex.mul_conj, map_sub, mul_sub, sub_mul]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        unfold F G
        ring
      _ = _ := by rw [equal x, equal y]; ring
  have sumZero : ∑ p : Y × Y, Complex.normSq (F p - G p) = 0 := by
    apply Complex.ofReal_inj.mp
    simpa using sumZeroC
  funext p
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp sumZero p (Finset.mem_univ p)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)

/-- At a regular power, equal bridge rows lie within a single
weight level when level projections preserve the column range. -/
theorem poleBridgeKernel_rows_eq_implies_weight_eq
    [DecidableEq X] [Nonempty Y] (A : Matrix X Y ℂ) (w : X → ℝ) {k : ℕ}
    (flat : ∀ i j, ‖A i j‖ = 1) (regular : IsRegularPolePower A w k)
    (preserves : ∀ level (z : X → ℂ), z ∈ LinearMap.range A.mulVecLin →
      levelProjector w level *ᵥ z ∈ LinearMap.range A.mulVecLin)
    (x y : X)
    (equal : ∀ z, poleBridgeKernel A w k x z = poleBridgeKernel A w k y z) :
    w x = w y := by
  let a₀ : Y := Classical.choice inferInstance
  have live : A x a₀ ≠ 0 := by
    intro zero
    simpa [zero] using flat x a₀
  let r (a : Y) := A x a * conj (A y a)
  have ratio (a : Y) : A x a = r a * A y a := by
    rw [show r a * A y a = A x a * (A y a * conj (A y a)) by unfold r; ac_rfl,
      mul_conj_one _ (flat y a), mul_one]
  have vectors := poleBridgeKernel_rows_eq_vectors A w k x y equal
  apply weight_eq_of_regular_pole_ratio A w regular preserves x y a₀ live r ratio
  intro a b active
  have entry := congrFun vectors (a, b)
  have h :
      A x a * conj (A x b) = A y a * conj (A y b) :=
    mul_right_cancel₀ active entry
  calc
    r a = (A x a * conj (A x b)) * (conj (A y a) * A x b) := by
      unfold r
      rw [show (A x a * conj (A x b)) * (conj (A y a) * A x b) =
        (A x a * conj (A y a)) * (A x b * conj (A x b)) by ac_rfl]
      rw [mul_conj_one _ (flat x b), mul_one]
    _ = (A y a * conj (A y b)) * (conj (A y a) * A x b) := by rw [h]
    _ = r b := by
      rw [show (A y a * conj (A y b)) * (conj (A y a) * A x b) =
        (A x b * conj (A y b)) * (A y a * conj (A y a)) by ac_rfl]
      rw [mul_conj_one _ (flat y a), mul_one]

end SymPlGH.TwoSorted
