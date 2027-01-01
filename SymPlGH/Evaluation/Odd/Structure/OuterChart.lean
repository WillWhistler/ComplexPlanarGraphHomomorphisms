module

public import SymPlGH.Evaluation.Frames.CarrierHom
public import SymPlGH.Evaluation.Odd.Structure.OuterFineLetter
public import SymPlGH.Core.CyclicCarrierProducts

/-!
# The charts `G_L`, `G_R` of the S-host are natural for the outer codes (Lemma 15.16)

Lemma 15.16 (`Z_R := G_L(D_L ⊗ A_R)`, the chart
`G_L(e_λ ⊗ e_y) := a^(1/2) P_λ Q_y`, `Q_y := U E_(yy) U^*`; `G_L` and `G_R` are
actual: `P_λ` is the left neutral action of `h_R^(1/2) J_L e_λ` and `Q_y` the right neutral action at the
column `y` transported by an edge of `H` and its conjugate; the two charts), Theorem 15.11 (the pointwise products of
the charge objects are natural for the old passages).

`End V = V ⊗ Vᵛ` is the tensor of the left carriers at grades `1` and `N − 1`. In its coordinates
`|i⟩⟨j| ↔ e_i ⊗ e_j` the two charts are, up to the scale `q^(-1/2)` that makes them isometric,

* `G_L(e_λ ⊗ e_y) = (1_λ · H e_y) ⊗ conj(H e_y)`: the coproduct of the right neutral algebra into the
  right carriers of grades `1` and `N − 1`, then the source `H` and its conjugate, then the pointwise
  product of the fine indicator with the first factor;
* `G_R(e_y ⊗ e_λ) = H e_y ⊗ conj(1_λ · H e_y)`, the same with the product on the second factor.

Each step is natural for both outer codes: the pointwise products and coproducts of the charge
objects at grades adding up modulo the period (Theorem 15.11,
`carrierPowerPassage_copyProduct`, `carrierPowerPassage_copyCoproduct`, the period seam), the
source `H` from the right to the left carrier at grades `1` and `N − 1` (Theorem 15.11, the source
square of `ComplexEntrance`; for `O_L` the square gives the inverse `Hᴴ`, resp. `Hᵀ`, and the
inverse of a natural map with a scalar inverse is natural), the inclusion of `D_L` (a restriction)
and the associator. So `G_L : D_L ⊗ A_R → End V` and `G_R : A_R ⊗ D_L → End V` are natural
isometries (`OddSupportPair.outerCharts_of_cyclic`), and the transition `T = G_R^* G_L` is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Powers

variable {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
  {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ}

/-- **The charged powers depend on the grade modulo the period.** -/
theorem ChargedDualLaws.power_mod (laws : ChargedDualLaws T N) {n m : ℕ} (h : n % N = m % N) :
    carrierPowerPassage T n = carrierPowerPassage T m := by
  have key : ∀ k, carrierPowerPassage T (k % N) = carrierPowerPassage T k := by
    intro k
    ext ⟨y, j⟩ ⟨i, x⟩
    exact congrFun (congrFun (supportedCarrierPower_mod _ (laws.normal y x) (laws.idem y x) N
      (by rw [laws.seam y x, supportedCarrierPower_zero]) k) j) i
  rw [← key n, h, key m]

end Powers

/-- If `x ^ N = 1` then `x ^ m = x ^ (m % N)`. -/
theorem pow_eq_pow_mod_of_pow_eq_one {x : ℂ} {N : ℕ} (h : x ^ N = 1) (m : ℕ) :
    x ^ m = x ^ (m % N) := by
  conv_lhs => rw [← Nat.mod_add_div m N, pow_add, pow_mul, h, one_pow, mul_one]

/-- A unitary `N`-th root of unity raised to `N - 1` is its conjugate. -/
theorem pow_pred_eq_star {x : ℂ} {N : ℕ} (pos : 0 < N) (h : x ^ N = 1) (u : x ∈ unitary ℂ) :
    x ^ (N - 1) = star x := by
  have hx : star x * x = 1 := Unitary.star_mul_self_of_mem u
  have e : x ^ (N - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel pos, h]
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  exact mul_right_cancel₀ hx0 (e.trans hx.symm)


section Charts

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- **The chart `G_L`** in the coordinates `|i⟩⟨j| ↔ e_i ⊗ e_j` of `End V`:
`G_L(e_λ ⊗ e_y) = q^(-1/2) (J e_λ · H e_y) ⊗ conj(H e_y)`. -/
def outerChartL (H : Matrix I I ℂ) (J : Matrix I S ℂ) : Matrix (I × I) (S × I) ℂ :=
  Matrix.of fun ij ly => hadamardClassScale I * (J ij.1 ly.1 * H ij.1 ly.2 * star (H ij.2 ly.2))

/-- **The chart `G_R`**: `G_R(e_y ⊗ e_λ) = q^(-1/2) H e_y ⊗ conj(J e_λ · H e_y)`. -/
def outerChartR (H : Matrix I I ℂ) (J : Matrix I S ℂ) : Matrix (I × I) (I × S) ℂ :=
  Matrix.of fun ij yl => hadamardClassScale I * (H ij.1 yl.1 * star (H ij.2 yl.1) * J ij.2 yl.2)

/-- Applying `copyᴴ ⊗ 1` reads a matrix on the diagonal of the first two coordinates. -/
theorem copyAdj_kron_one_mul_apply {V : Type} [Fintype V] (M : Matrix ((I × I) × I) V ℂ)
    (i j : I) (v : V) :
    (((coordinateCopy (C := I))ᴴ ⊗ₖ (1 : Matrix I I ℂ)) * M) (i, j) v = M ((i, i), j) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((i, i), j)]
  · simp [kroneckerMap_apply, coordinateCopy, Matrix.one_apply]
  · rintro ⟨⟨a, b⟩, c⟩ _ h
    simp only [kroneckerMap_apply, conjTranspose_apply, coordinateCopy, Matrix.one_apply]
    by_cases e : (a, b) = (i, i)
    · have hc : ¬ j = c := by
        rintro rfl
        exact h (by rw [e])
      simp [hc]
    · simp [e]
  · simp

/-- Applying `1 ⊗ copyᴴ` reads a matrix on the diagonal of the last two coordinates. -/
theorem one_kron_copyAdj_mul_apply {V : Type} [Fintype V] (M : Matrix (I × (I × I)) V ℂ)
    (i j : I) (v : V) :
    (((1 : Matrix I I ℂ) ⊗ₖ (coordinateCopy (C := I))ᴴ) * M) (i, j) v = M (i, (j, j)) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, (j, j))]
  · simp [kroneckerMap_apply, coordinateCopy, Matrix.one_apply]
  · rintro ⟨a, ⟨b, c⟩⟩ _ h
    simp only [kroneckerMap_apply, conjTranspose_apply, coordinateCopy, Matrix.one_apply]
    by_cases e : (b, c) = (j, j)
    · have ha : ¬ i = a := by
        rintro rfl
        exact h (by rw [e])
      simp [ha]
    · simp [e]
  · simp

/-- The entry of `(A ⊗ₖ B)` times the COPY at `((i, j), y)` is `A i y * B j y`. -/
theorem kron_mul_copy_apply (A B : Matrix I I ℂ) (i j y : I) :
    ((A ⊗ₖ B) * coordinateCopy (C := I)) (i, j) y = A i y * B j y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y, y)]
  · simp [kroneckerMap_apply, coordinateCopy]
  · rintro ⟨a, b⟩ _ h
    simp [coordinateCopy, h]
  · simp

/-- The entry of the adjoint reassociation matrix times `B` at `((x, (y, z)), v)` is `B ((x, y), z)
    v`. -/
theorem assocMat_adj_mul_apply {V : Type} [Fintype V] (B : Matrix ((I × I) × I) V ℂ) (x y z : I)
    (v : V) : ((Carrier.assocMat I I I)ᴴ * B) (x, (y, z)) v = B ((x, y), z) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [Carrier.assocMat]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    simp only [conjTranspose_apply, Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · simp
  · simp

/-- The chart `G_L` as a composite: coproduct and sources, inclusion, associator, product. -/
theorem outerChartL_eq (H : Matrix I I ℂ) (J : Matrix I S ℂ) :
    outerChartL H J = hadamardClassScale I •
      (((coordinateCopy (C := I))ᴴ ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.assocMat I I I *
        (J ⊗ₖ ((H ⊗ₖ H.map star) * coordinateCopy (C := I))))) := by
  ext ⟨i, j⟩ ⟨l, y⟩
  rw [Matrix.smul_apply,copyAdj_kron_one_mul_apply, Carrier.assocMat_mul_apply, kroneckerMap_apply,
    kron_mul_copy_apply]
  simp only [outerChartL, of_apply, map_apply, smul_eq_mul]
  ring

/-- The chart `G_R` as a composite. -/
theorem outerChartR_eq (H : Matrix I I ℂ) (J : Matrix I S ℂ) :
    outerChartR H J = hadamardClassScale I •
      (((1 : Matrix I I ℂ) ⊗ₖ (coordinateCopy (C := I))ᴴ) * ((Carrier.assocMat I I I)ᴴ *
        (((H ⊗ₖ H.map star) * coordinateCopy (C := I)) ⊗ₖ J))) := by
  ext ⟨i, j⟩ ⟨y, l⟩
  rw [Matrix.smul_apply,one_kron_copyAdj_mul_apply, assocMat_adj_mul_apply, kroneckerMap_apply,
    kron_mul_copy_apply]
  simp only [outerChartR, of_apply, map_apply, smul_eq_mul]

variable {H : Matrix I I ℂ} {J : Matrix I S ℂ}

/-- The columns of a Hadamard matrix are orthogonal of squared norm `|I|`. -/
theorem sum_star_mul_of_hadamard (had : H.IsHadamard) (y y' : I) :
    ∑ j, H j y * star (H j y') = if y' = y then (Fintype.card I : ℂ) else 0 := by
  have e := congrFun (congrFun had.conjTranspose_mul y') y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
  simp only [conjTranspose_apply] at e
  rw [Finset.sum_congr rfl fun j _ => mul_comm (H j y) (star (H j y')), e]
  split_ifs <;> simp

/-- **`G_L` is an isometry.** -/
theorem outerChartL_isometry (had : H.IsHadamard) (iso : Jᴴ * J = 1) :
    (outerChartL H J)ᴴ * outerChartL H J = 1 := by
  ext ⟨l, y⟩ ⟨l', y'⟩
  have unit : ∀ i y, star (H i y) * H i y = 1 := fun i y =>
    Unitary.star_mul_self_of_mem (had.apply_mem i y)
  have scale : star (hadamardClassScale I) * hadamardClassScale I = (Fintype.card I : ℂ)⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  have card : (Fintype.card I : ℂ) ≠ 0 := by
    have : Nonempty I := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact absurd (congrFun (congrFun iso l) l) (by simp [Matrix.mul_apply])
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ((outerChartL H J)ᴴ * outerChartL H J) (l, y) (l', y')
      = star (hadamardClassScale I) * hadamardClassScale I *
          ((∑ i, star (J i l) * J i l' * (star (H i y) * H i y')) *
            ∑ j, H j y * star (H j y')) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, outerChartL,
          of_apply, star_mul', star_star]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (1 : Matrix (S × I) (S × I) ℂ) (l, y) (l', y') := by
        first | rw [sum_star_mul_of_hadamard had, scale, Matrix.one_apply] | (rw [sum_star_mul_of_hadamard had, scale]; dsimp only; rw [Matrix.one_apply])
        by_cases hy : y' = y
        · subst hy
          simp only [unit, mul_one, ite_true]
          have e := congrFun (congrFun iso l) l'
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at e
          rw [e]
          by_cases hl : l = l'
          · subst hl; simp [inv_mul_cancel₀ card]
          · simp [hl]
        · simp [hy, Ne.symm hy]

/-- **`G_R` is an isometry.** -/
theorem outerChartR_isometry (had : H.IsHadamard) (iso : Jᴴ * J = 1) :
    (outerChartR H J)ᴴ * outerChartR H J = 1 := by
  ext ⟨y, l⟩ ⟨y', l'⟩
  have unit : ∀ i y, star (H i y) * H i y = 1 := fun i y =>
    Unitary.star_mul_self_of_mem (had.apply_mem i y)
  have scale : star (hadamardClassScale I) * hadamardClassScale I = (Fintype.card I : ℂ)⁻¹ := by
    rw [hadamardClassScale_adjoint, hadamardClassScale_mul_self]
  have card : (Fintype.card I : ℂ) ≠ 0 := by
    have : Nonempty I := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact absurd (congrFun (congrFun iso l) l) (by simp [Matrix.mul_apply])
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∀ y y', ∑ i, star (H i y) * H i y' = if y = y' then (Fintype.card I : ℂ) else 0 := by
    intro y y'
    have e := congrFun (congrFun had.conjTranspose_mul y) y'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simp only [conjTranspose_apply] at e
    rw [e]
    split_ifs <;> simp
  calc ((outerChartR H J)ᴴ * outerChartR H J) (y, l) (y', l')
      = star (hadamardClassScale I) * hadamardClassScale I *
          ((∑ i, star (H i y) * H i y') *
            ∑ j, star (J j l) * J j l' * (H j y * star (H j y'))) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, outerChartR,
          of_apply, star_mul', star_star]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (1 : Matrix (I × S) (I × S) ℂ) (y, l) (y', l') := by
        first | rw [hsum, scale, Matrix.one_apply] | (rw [hsum, scale]; dsimp only; rw [Matrix.one_apply])
        by_cases hy : y = y'
        · subst hy
          have hu : ∀ j, H j y * star (H j y) = 1 := fun j => by rw [mul_comm]; exact unit j y
          simp only [hu, mul_one, ite_true]
          have e := congrFun (congrFun iso l) l'
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at e
          rw [e]
          by_cases hl : l = l'
          · subst hl; simp [inv_mul_cancel₀ card]
          · simp [hl]
        · simp [hy]

end Charts

open SymPlGH.TwoSorted
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- For a Hadamard core, raising entries to `period - 1` is conjugation. -/
theorem core_map_pow_pred (C : FramedCyclicPresentation D period) (had : (core D.presentation).IsHadamard) :
    (core D.presentation).map (· ^ (period - 1)) = (core D.presentation).map star := by
  ext i j
  simp only [map_apply]
  refine pow_pred_eq_star C.entryPositive ?_ (had.apply_mem i j)
  simp only [core, of_apply]
  rw [← map_pow, C.entryPeriodic, map_one]

/-- For a Hadamard core, the transpose with entries raised to `period - 1` is the adjoint. -/
theorem core_transpose_map_pow_pred (C : FramedCyclicPresentation D period)
    (had : (core D.presentation).IsHadamard) :
    (core D.presentation)ᵀ.map (· ^ (period - 1)) = (core D.presentation)ᴴ := by
  ext i j
  simp only [map_apply, transpose_apply, conjTranspose_apply]
  refine pow_pred_eq_star C.entryPositive ?_ (had.apply_mem j i)
  simp only [core, of_apply]
  rw [← map_pow, C.entryPeriodic, map_one]

/-- `(N - 1)^2` is one modulo `N`. -/
theorem sq_pred_mod {N : ℕ} (pos : 0 < N) : (N - 1) * (N - 1) % N = 1 % N := by
  rcases N with _ | k
  · exact absurd pos (lt_irrefl 0)
  · simp only [Nat.add_sub_cancel]
    have e : k * k + (k + 1) * 2 = (k + 1) * (k + 1) + 1 := by ring
    calc k * k % (k + 1) = (k * k + (k + 1) * 2) % (k + 1) := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = ((k + 1) * (k + 1) + 1) % (k + 1) := by rw [e]
      _ = 1 % (k + 1) := by rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Raising the entries of the transposed core to `(period - 1)²` returns it. -/
theorem core_transpose_map_pow_sq_pred (C : FramedCyclicPresentation D period) :
    (core D.presentation)ᵀ.map (· ^ ((period - 1) * (period - 1))) = (core D.presentation)ᵀ := by
  ext i j
  simp only [map_apply, transpose_apply]
  have h : (core D.presentation) j i ^ period = 1 := by
    simp only [core, of_apply]
    rw [← map_pow, C.entryPeriodic, map_one]
  rw [pow_eq_pow_mod_of_pow_eq_one h, sq_pred_mod C.entryPositive,
    ← pow_eq_pow_mod_of_pow_eq_one h, pow_one]

/-- For a Hadamard matrix, its conjugate times its transpose is a multiple of the identity. -/
theorem conj_mul_transpose_of_hadamard {H : Matrix (Fin q) (Fin q) ℂ} (had : H.IsHadamard) :
    H.map star * Hᵀ = (Fintype.card (Fin q) : ℂ) • 1 ∧ Hᵀ * H.map star = (Fintype.card (Fin q) : ℂ) • 1 := by
  constructor
  · ext i k
    have e := congrArg star (congrFun (congrFun had.mul_conjTranspose i) k)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simp only [conjTranspose_apply, star_sum, star_mul', star_star] at e
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [map_apply, transpose_apply]
    rw [e]
    split_ifs <;> simp
  · ext i k
    have e := congrArg star (congrFun (congrFun had.conjTranspose_mul i) k)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    simp only [conjTranspose_apply, star_sum, star_mul', star_star] at e
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [map_apply, transpose_apply]
    rw [e]
    split_ifs <;> simp

end SymPlGH.Evaluation.Odd
