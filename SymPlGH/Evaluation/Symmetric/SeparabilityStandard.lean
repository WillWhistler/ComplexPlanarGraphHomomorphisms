module

public import SymPlGH.Evaluation.Symmetric.SeparabilityCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# A separability operator of rank one onto the unit forces dimension `d²`

See Lemma 15.17 and Section 15: the rank-one projection onto `eta / |eta|` is the separability tensor of `X`, `H_Y` is
a matrix superalgebra `End(S_Y)` with `dim S_Y = d_B`, in a queer algebra the corner at a nonzero even projection has
dimension at least two, and the form of `B` is the standard trace.

Let `(M, u, γ)` be a special dagger Frobenius matrix superalgebra on `ℂ^n` whose separability operator is
`z ↦ (⟨u, z⟩ / d²) u`, with `‖u‖² = d²` for a positive integer `d`; no trace property of the counit `z ↦ ⟨u, z⟩` is
assumed. Then `n = d²` (`card_eq_sq_of_sep`), so the counit is an ordinary trace by `frob_trace_of_unitNorm`.

The algebra is graded-simple (`imageFrob_gradedSimple`), so by the graded classification it has a chart as
`End(ℂ^{p|q})` (`FrobMatChart`) or as `M_k ⊗ Cl_1` (`FrobQueerChart`). In a chart the counit is `X ↦ Tr(ρ X)` for a
density `ρ` (`density`), and the inner product is `Tr(ρ X^† Y)`; so `ρ` is self-adjoint (`density_herm`) and
positive (`density_eq_zero_of_mulVec`), hence invertible. The cup `M^† u` is `Σ_{ab} E_{ab} ⊗ ρ⁻¹ E_{ba}`, with a
second copy on the odd part in the queer case (`cup_eq_sum_of_pairing`, `FrobMatChart.cup_eq`,
`FrobQueerChart.cup_eq`). On an even element `X` the separability operator is `Tr(X ρ⁻¹) 1`, twice that in the queer
case. Comparing with
`Tr(ρ X) / d² · 1` gives `ρ² = d²`, resp. `ρ² = 2 d²`; so `ρ = d`, resp. `ρ = √2 d`, by positivity
(`density_eq_of_sq`), and `Tr ρ = ‖u‖² = d²` gives `p + q = d` (`FrobMatChart.card_eq`), resp. `d² = 2 k²`, which
has no solution (`FrobQueerChart.false_of_sep`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix OrderedCoordinateMatrix SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.Super (GradedStarSub GradedSimple gradingOp graded_classification matrixModel queerModel sgn
  sgn_add sgn_mul_self sgn_zero sgn_one zmod2_cases gradingOp_mul_self gradingOp_conj_apply)
open scoped Kronecker ComplexOrder

variable {n : ℕ} {M : Matrix (Fin n) (Fin n × Fin n) ℂ} {u : Fin n → ℂ} {γ : Matrix (Fin n) (Fin n) ℂ}

/-! ### The cup from its pairings -/

/-- The inner product of two tensor vectors is the product of the inner products of the factors. -/
theorem star_vecTensor_dotProduct (a x b y : Fin n → ℂ) :
    star (vecTensor a b) ⬝ᵥ vecTensor x y = (star a ⬝ᵥ x) * (star b ⬝ᵥ y) :=
  inner_vecTensor a x b y

/-- A vector of the tensor square is determined by its pairings with the product vectors. -/
theorem eq_of_pairing_vecTensor {w w' : Fin n × Fin n → ℂ}
    (h : ∀ x y : Fin n → ℂ, star w ⬝ᵥ vecTensor x y = star w' ⬝ᵥ vecTensor x y) : w = w' := by
  have e : ∀ (v : Fin n × Fin n → ℂ) (a b : Fin n),
      star v ⬝ᵥ vecTensor (Pi.single a 1) (Pi.single b 1) = star (v (a, b)) := by
    intro v a b
    rw [dotProduct, Fintype.sum_eq_single (a, b)]
    · simp [vecTensor]
    · rintro ⟨a', b'⟩ hne
      by_cases ha : a' = a
      · have hb : b' ≠ b := fun hb => hne (by rw [ha, hb])
        simp [vecTensor, hb]
      · simp [vecTensor, ha]
  funext ab
  have h1 := h (Pi.single ab.1 1) (Pi.single ab.2 1)
  rw [e, e] at h1
  exact star_injective h1

/-- Pairing the cup vector with a tensor vector is pairing the unit with the product. -/
theorem cup_pairing (w : Fin n × Fin n → ℂ) : star (Mᴴ *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (M *ᵥ w) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

/-- **The cup from a pairing**: if `Σ_i ⟨a_i, x⟩ ⟨b_i, y⟩ = ⟨u, x y⟩` for all `x, y`, then
`M^† u = Σ_i a_i ⊗ b_i`. -/
theorem cup_eq_sum_of_pairing {ι : Type} [Fintype ι] (a b : ι → Fin n → ℂ)
    (h : ∀ x y, ∑ i, (star (a i) ⬝ᵥ x) * (star (b i) ⬝ᵥ y) = star u ⬝ᵥ (M *ᵥ vecTensor x y)) :
    Mᴴ *ᵥ u = ∑ i, vecTensor (a i) (b i) := by
  refine eq_of_pairing_vecTensor fun x y => ?_
  rw [cup_pairing, ← h, star_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => (star_vecTensor_dotProduct _ _ _ _).symm

/-- **The separability operator on an even vector through a cup expansion**: `z ↦ Σ_i a_i z b_i`. -/
theorem sepVec_of_cup {ι : Type} [Fintype ι] (a b : ι → Fin n → ℂ)
    (hcup : Mᴴ *ᵥ u = ∑ i, vecTensor (a i) (b i)) {z : Fin n → ℂ} (hz : γ *ᵥ z = z) :
    sepVec M u γ z = ∑ i, M *ᵥ vecTensor (a i) (M *ᵥ vecTensor z (b i)) := by
  rw [sepVec, hcup, sepAt_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sepAt_vecTensor, flip_of_even γ hz]

/-- **The Frobenius form**: `⟨u, x^* y⟩ = ⟨x, y⟩`. -/
theorem frob_form (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (x y : Fin n → ℂ) :
    star u ⬝ᵥ (M *ᵥ vecTensor (frobStar M u x) y) = star x ⬝ᵥ y := by
  rw [← leftAction_mulVec M (frobStar M u x) y]
  show star u ⬝ᵥ (leftOf M (frobStar M u x) *ᵥ y) = _
  rw [frob_left_star M u laws, dotProduct_mulVec, ← star_mulVec, leftAction_mulVec, frob_unit_right M u laws]

/-- The counit vanishes on odd vectors. -/
theorem counit_odd (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) {v : Fin n → ℂ} (hv : γ *ᵥ v = -v) :
    star u ⬝ᵥ v = 0 := by
  have h : star u ⬝ᵥ (γ *ᵥ v) = star u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← hγh, ← star_mulVec, hγu]
  rw [hv, dotProduct_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

/-! ### Densities of functionals on a full matrix algebra -/

section Density

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The density of a linear functional on `End(ℂ^P)`: `f X = Tr(ρ X)` (`trace_density_mul`). -/
def density (f : Matrix P P ℂ →ₗ[ℂ] ℂ) : Matrix P P ℂ := Matrix.of fun j i => f (single i j 1)

omit [Fintype P] in
/-- The entries of the density matrix of a functional are its values on the matrix units. -/
theorem density_apply (f : Matrix P P ℂ →ₗ[ℂ] ℂ) (i j : P) : density f i j = f (single j i 1) := rfl

/-- A linear functional on matrices is the sum of the entries weighted by its values on the matrix
    units. -/
theorem eval_eq_sum_single (f : Matrix P P ℂ →ₗ[ℂ] ℂ) (X : Matrix P P ℂ) :
    f X = ∑ i, ∑ j, X i j * f (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul]

/-- The trace of the density matrix of a functional times a matrix is the value of the functional. -/
theorem trace_density_mul (f : Matrix P P ℂ →ₗ[ℂ] ℂ) (X : Matrix P P ℂ) :
    (density f * X).trace = f X := by
  rw [eval_eq_sum_single f X, Matrix.trace]
  simp only [diag_apply, Matrix.mul_apply, density_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `Σ_{ab} E_{ab} Y E_{ba} = Tr(Y) 1`. -/
theorem sum_single_mul_single (Y : Matrix P P ℂ) :
    ∑ ab : P × P, single ab.1 ab.2 (1 : ℂ) * Y * single ab.2 ab.1 1 = Y.trace • (1 : Matrix P P ℂ) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · simp only [single_mul_mul_single, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.trace, diag_apply, single_apply, true_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
    split_ifs <;> simp
  · intro a ha
    exact Finset.sum_eq_zero fun b _ => by simp [single_mul_mul_single, ha]

omit [DecidableEq P] in
/-- The sum over index pairs of the entry products of two matrices is the trace of their product. -/
theorem sum_mul_apply_eq_trace (A B : Matrix P P ℂ) :
    ∑ ab : P × P, A ab.1 ab.2 * B ab.2 ab.1 = (A * B).trace := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]

/-- **The pairing of the cup in a chart**: `Σ_{ab} Tr(ρ E_{ba} X) Tr(ρ E_{ab} ρ' Y) = Tr(ρ X Y)` for `ρ ρ' = 1`. -/
theorem sum_trace_pairing (ρ ρ' X Y : Matrix P P ℂ) (h : ρ * ρ' = 1) :
    ∑ ab : P × P, (ρ * (single ab.2 ab.1 1 * X)).trace * (ρ * (single ab.1 ab.2 1 * ρ' * Y)).trace =
      (ρ * (X * Y)).trace := by
  have e1 : ∀ a b : P, (ρ * (single b a 1 * X)).trace = (X * ρ) a b := by
    intro a b
    rw [trace_mul_comm, Matrix.mul_assoc, trace_single_mul, one_smul]
  have e2 : ∀ a b : P, (ρ * (single a b 1 * ρ' * Y)).trace = (ρ' * (Y * ρ)) b a := by
    intro a b
    rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, trace_single_mul, one_smul]
  simp only [e1, e2]
  calc _ = ((X * ρ) * (ρ' * (Y * ρ))).trace := sum_mul_apply_eq_trace _ _
    _ = (X * (ρ * ρ') * (Y * ρ)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * (X * Y)).trace := by rw [h, Matrix.mul_one, ← Matrix.mul_assoc, trace_mul_comm]

/-- Conjugation by a grading on a matrix unit. -/
theorem conj_single_eq_smul (par : P → ZMod 2) (i j : P) (c : ℂ) :
    gradingOp par * single i j c * gradingOp par = (sgn (par i) * sgn (par j)) • single i j c := by
  ext a b
  rw [gradingOp_conj_apply, sgn_add, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp

/-- The signs of two different parities multiply to minus one. -/
theorem sgn_mul_of_ne {a b : ZMod 2} (h : a ≠ b) : sgn a * sgn b = -1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact absurd rfl h
  · rw [sgn_zero, sgn_one, one_mul]
  · rw [sgn_zero, sgn_one, mul_one]
  · exact absurd rfl h

/-- The signs of equal parities multiply to one. -/
theorem sgn_mul_of_eq {a b : ZMod 2} (h : a = b) : sgn a * sgn b = 1 := by
  rw [h, sgn_mul_self]

/-- An even matrix vanishes between basis vectors of different parities. -/
theorem eq_zero_of_conj {par : P → ZMod 2} {A : Matrix P P ℂ} (hA : gradingOp par * A * gradingOp par = A)
    {i j : P} (hij : par i ≠ par j) : A i j = 0 := by
  have h := congrFun (congrFun hA i) j
  rw [gradingOp_conj_apply, sgn_add, sgn_mul_of_ne hij, neg_one_mul] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- The inverse of an even matrix is even. -/
theorem inv_conj {G A : Matrix P P ℂ} (hG : G * G = 1) (hA : G * A * G = A) : G * A⁻¹ * G = A⁻¹ := by
  have hGi : G⁻¹ = G := Matrix.inv_eq_left_inv hG
  conv_rhs => rw [← hA]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hGi, ← Matrix.mul_assoc]

variable {ρ : Matrix P P ℂ} {Ψ : Matrix P P ℂ → (Fin n → ℂ)}

/-- **The density is self-adjoint** when `Tr(ρ X^† Y)` is the inner product of `Ψ X` and `Ψ Y`. -/
theorem density_herm (hΨ : ∀ X Y, star (Ψ X) ⬝ᵥ Ψ Y = (ρ * (Xᴴ * Y)).trace) : ρᴴ = ρ := by
  have hc : ∀ Y, star (ρ * Y).trace = (ρ * Yᴴ).trace := by
    intro Y
    have h1 := hΨ 1 Y
    have h2 := hΨ Y 1
    rw [conjTranspose_one, Matrix.one_mul] at h1
    rw [Matrix.mul_one] at h2
    rw [← h1, ← h2]
    exact (star_dotProduct _ _).symm
  ext i j
  have h := hc (single j i 1)
  rw [conjTranspose_single, star_one, trace_mul_comm ρ, trace_single_mul, trace_mul_comm ρ, trace_single_mul,
    one_smul, one_smul] at h
  rw [conjTranspose_apply, ← h, star_star]

/-- **Positivity of the density**: `ρ w = -t w` with `t ≥ 0` forces `w = 0`. -/
theorem density_eq_zero_of_mulVec (hΨ : ∀ X Y, star (Ψ X) ⬝ᵥ Ψ Y = (ρ * (Xᴴ * Y)).trace)
    (hinj : ∀ X, Ψ X = 0 → X = 0) {t : ℝ} (ht : 0 ≤ t) {w : P → ℂ} (hw : ρ *ᵥ w = -((t : ℂ) • w)) :
    w = 0 := by
  rcases isEmpty_or_nonempty P with hP | ⟨⟨i₀⟩⟩
  · funext i
    exact hP.elim i
  set X : Matrix P P ℂ := vecMulVec (Pi.single i₀ 1) (star w) with hX
  have hXX : ∀ l k, (Xᴴ * X) l k = w l * star (w k) := by
    intro l k
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [hX, vecMulVec_apply]
    · intro i _ hi
      simp [hX, vecMulVec_apply, hi]
    · simp
  have htr : (ρ * (Xᴴ * X)).trace = star w ⬝ᵥ (ρ *ᵥ w) := by
    have e : ∀ k, (ρ * (Xᴴ * X)) k k = star (w k) * (ρ *ᵥ w) k := by
      intro k
      rw [Matrix.mul_apply]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hXX]; ring
    simp only [Matrix.trace, diag_apply, e, dotProduct, Pi.star_apply]
  have hpos : star (Ψ X) ⬝ᵥ Ψ X = -((t : ℂ) * (star w ⬝ᵥ w)) := by
    rw [hΨ, htr, hw, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have h0 : star (Ψ X) ⬝ᵥ Ψ X = 0 := by
    refine le_antisymm ?_ (dotProduct_star_self_nonneg _)
    rw [hpos, neg_nonpos]
    exact mul_nonneg (Complex.zero_le_real.mpr ht) (dotProduct_star_self_nonneg _)
  have hX0 : X = 0 := hinj X (dotProduct_star_self_eq_zero.mp h0)
  funext j
  have := congrFun (congrFun hX0 i₀) j
  simpa [hX, vecMulVec_apply] using this

/-- **The density is invertible.** -/
theorem density_mul_inv (hΨ : ∀ X Y, star (Ψ X) ⬝ᵥ Ψ Y = (ρ * (Xᴴ * Y)).trace)
    (hinj : ∀ X, Ψ X = 0 → X = 0) : ρ * ρ⁻¹ = 1 ∧ ρ⁻¹ * ρ = 1 := by
  have hdet : IsUnit ρ.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hρv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    exact hv (density_eq_zero_of_mulVec hΨ hinj le_rfl
      (by rw [hρv, Complex.ofReal_zero, zero_smul, neg_zero]))
  exact ⟨mul_nonsing_inv ρ hdet, nonsing_inv_mul ρ hdet⟩

/-- **A positive density with square `μ²` is `μ`.** -/
theorem density_eq_of_sq (hΨ : ∀ X Y, star (Ψ X) ⬝ᵥ Ψ Y = (ρ * (Xᴴ * Y)).trace)
    (hinj : ∀ X, Ψ X = 0 → X = 0) {μ : ℝ} (hμ : 0 ≤ μ) (hsq : ρ * ρ = ((μ : ℂ) ^ 2) • 1) :
    ρ = (μ : ℂ) • 1 := by
  have hv : ∀ v, ρ *ᵥ v = (μ : ℂ) • v := by
    intro v
    have h1 : ρ *ᵥ (ρ *ᵥ v - (μ : ℂ) • v) = -((μ : ℂ) • (ρ *ᵥ v - (μ : ℂ) • v)) := by
      rw [mulVec_sub, mulVec_mulVec, hsq, smul_mulVec, one_mulVec, mulVec_smul, smul_sub, neg_sub, smul_smul,
        ← sq]
    exact sub_eq_zero.mp (density_eq_zero_of_mulVec hΨ hinj hμ h1)
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at this
  rw [this, Matrix.smul_apply, Pi.smul_apply, Matrix.one_apply, Pi.single_apply]

end Density

/-! ### The matrix type -/

section MatrixType

variable {P : Type} [Fintype P] [DecidableEq P]

variable (M u γ) in
/-- **A chart of the Frobenius superalgebra as the matrix superalgebra `End(ℂ^P)`**, `ℂ^P` with the parities
`parP`: a linear isomorphism carrying the matrix product, the identity, the adjoint and `X ↦ Γ X Γ` to the product,
the unit, the star and the parity. -/
structure FrobMatChart (parP : P → ZMod 2) where
  Φ : Matrix P P ℂ ≃ₗ[ℂ] (Fin n → ℂ)
  prod : ∀ X Y, M *ᵥ vecTensor (Φ X) (Φ Y) = Φ (X * Y)
  unit : Φ 1 = u
  adj : ∀ X, frobStar M u (Φ X) = Φ Xᴴ
  parity : ∀ X, γ *ᵥ Φ X = Φ (gradingOp parP * X * gradingOp parP)

namespace FrobMatChart

variable {parP : P → ZMod 2} (C : FrobMatChart M u γ parP)

/-- The counit in the chart, `X ↦ ⟨u, Φ X⟩`. -/
def counit : Matrix P P ℂ →ₗ[ℂ] ℂ where
  toFun X := star u ⬝ᵥ C.Φ X
  map_add' X Y := by rw [map_add, dotProduct_add]
  map_smul' c X := by rw [map_smul, dotProduct_smul]; rfl

/-- The density of the counit in the chart. -/
def ρ : Matrix P P ℂ := density C.counit

/-- The trace of the density times a matrix is the counit applied to its image. -/
theorem trace_ρ_mul (X : Matrix P P ℂ) : (C.ρ * X).trace = star u ⬝ᵥ C.Φ X := trace_density_mul _ X

/-- The entries of the density are the counit values on the images of the matrix units. -/
theorem ρ_apply (i j : P) : C.ρ i j = star u ⬝ᵥ C.Φ (single j i 1) := rfl

/-- For a special dagger Frobenius multiplication, the inner product of two images is the trace
    pairing of the matrices. -/
theorem inner_eq (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (X Y : Matrix P P ℂ) :
    star (C.Φ X) ⬝ᵥ C.Φ Y = (C.ρ * (Xᴴ * Y)).trace := by
  rw [C.trace_ρ_mul, ← C.prod, ← C.adj, frob_form laws]

/-- The matrix map is injective. -/
theorem Φ_eq_zero {X : Matrix P P ℂ} (h : C.Φ X = 0) : X = 0 := (LinearEquiv.map_eq_zero_iff C.Φ).mp h

/-- For a special dagger Frobenius multiplication, the density is Hermitian. -/
theorem ρ_herm (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) : C.ρᴴ = C.ρ :=
  density_herm (Ψ := fun X => C.Φ X) (C.inner_eq laws)

/-- The scalar `ρ` is invertible. -/
theorem mul_inv (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) : C.ρ * C.ρ⁻¹ = 1 ∧ C.ρ⁻¹ * C.ρ = 1 :=
  density_mul_inv (Ψ := fun X => C.Φ X) (C.inner_eq laws) fun _ => C.Φ_eq_zero

/-- The density has no entries between indices of different parity. -/
theorem ρ_even (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) {i j : P} (hij : parP i ≠ parP j) : C.ρ i j = 0 := by
  rw [C.ρ_apply]
  apply counit_odd hγh hγu
  rw [C.parity, conj_single_eq_smul, sgn_mul_of_ne (Ne.symm hij), neg_one_smul, map_neg]

/-- The density commutes with the grading operator. -/
theorem ρ_conj (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) : gradingOp parP * C.ρ * gradingOp parP = C.ρ := by
  ext i j
  rw [gradingOp_conj_apply, sgn_add]
  by_cases h : parP i = parP j
  · rw [sgn_mul_of_eq h, one_mul]
  · rw [C.ρ_even hγh hγu h, mul_zero]

/-- **The cup in the chart**: `M^† u = Σ_{ab} Φ E_{ab} ⊗ Φ (ρ⁻¹ E_{ba})`. -/
theorem cup_eq (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) :
    Mᴴ *ᵥ u = ∑ ab : P × P, vecTensor (C.Φ (single ab.1 ab.2 1)) (C.Φ (C.ρ⁻¹ * single ab.2 ab.1 1)) := by
  have hρih : C.ρ⁻¹ᴴ = C.ρ⁻¹ := by rw [conjTranspose_nonsing_inv, C.ρ_herm laws]
  refine cup_eq_sum_of_pairing _ _ fun x y => ?_
  obtain ⟨X, rfl⟩ := C.Φ.surjective x
  obtain ⟨Y, rfl⟩ := C.Φ.surjective y
  simp only [C.inner_eq laws, conjTranspose_mul, conjTranspose_single, star_one, hρih]
  rw [C.prod, ← C.trace_ρ_mul]
  exact sum_trace_pairing _ _ X Y (C.mul_inv laws).1

/-- **The separability operator on an even element of the chart**: `Φ X ↦ Tr(X ρ⁻¹) u`. -/
theorem sepVec_even (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (X : Matrix P P ℂ)
    (hX : gradingOp parP * X * gradingOp parP = X) : sepVec M u γ (C.Φ X) = (X * C.ρ⁻¹).trace • u := by
  have hz : γ *ᵥ C.Φ X = C.Φ X := by rw [C.parity, hX]
  calc sepVec M u γ (C.Φ X)
        = ∑ ab : P × P, C.Φ (single ab.1 ab.2 1 * (X * C.ρ⁻¹) * single ab.2 ab.1 1) := by
          rw [sepVec_of_cup _ _ (C.cup_eq laws) hz]
          simp only [C.prod, Matrix.mul_assoc]
    _ = C.Φ ((X * C.ρ⁻¹).trace • 1) := by rw [← map_sum, sum_single_mul_single]
    _ = (X * C.ρ⁻¹).trace • u := by rw [map_smul, C.unit]

include C in
/-- **The matrix type has the size of the loop**: if the separability operator is `z ↦ (⟨u, z⟩ / d²) u` on even
vectors and `‖u‖² = d²`, the chart is `End(ℂ^d)`. -/
theorem card_eq (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) {d : ℕ}
    (hd : 0 < d) (hnorm : star u ⬝ᵥ u = (d : ℂ) ^ 2)
    (hsep : ∀ z, γ *ᵥ z = z → sepVec M u γ z = ((star u ⬝ᵥ z) / (d : ℂ) ^ 2) • u) :
    Fintype.card P = d := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hu0 : u ≠ 0 := fun h => hd2 (by rw [← hnorm, h, dotProduct_zero])
  obtain ⟨hρi, -⟩ := C.mul_inv laws
  have htr : ∀ X, gradingOp parP * X * gradingOp parP = X →
      (X * C.ρ⁻¹).trace = (C.ρ * X).trace / (d : ℂ) ^ 2 := by
    intro X hX
    have hz : γ *ᵥ C.Φ X = C.Φ X := by rw [C.parity, hX]
    have h := hsep _ hz
    rw [C.sepVec_even laws X hX, ← C.trace_ρ_mul] at h
    exact smul_left_injective ℂ hu0 h
  have hinv : C.ρ⁻¹ = (1 / (d : ℂ) ^ 2) • C.ρ := by
    have hGi := inv_conj gradingOp_mul_self (C.ρ_conj hγh hγu)
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hij : parP i = parP j
    · have h := htr (single j i 1) (by rw [conj_single_eq_smul, sgn_mul_of_eq hij.symm, one_smul])
      rw [trace_single_mul, trace_mul_comm, trace_single_mul, one_smul, one_smul] at h
      rw [h]
      ring
    · rw [C.ρ_even hγh hγu hij, mul_zero]
      exact eq_zero_of_conj hGi hij
  have hsq : C.ρ * C.ρ = (((d : ℝ) : ℂ) ^ 2) • 1 := by
    have h := hρi
    rw [hinv, Matrix.mul_smul] at h
    rw [Complex.ofReal_natCast, ← h, smul_smul, mul_one_div_cancel hd2, one_smul]
  have hρ1 : C.ρ = ((d : ℝ) : ℂ) • 1 :=
    density_eq_of_sq (Ψ := fun X => C.Φ X) (C.inner_eq laws) (fun _ => C.Φ_eq_zero) (Nat.cast_nonneg d) hsq
  have htrρ : C.ρ.trace = (d : ℂ) ^ 2 := by
    rw [← Matrix.mul_one C.ρ, C.trace_ρ_mul, C.unit, hnorm]
  rw [hρ1, trace_smul, trace_one, smul_eq_mul, Complex.ofReal_natCast] at htrρ
  have hcard : (Fintype.card P : ℂ) = d := by
    apply mul_left_cancel₀ hd0
    rw [htrρ, sq]
  exact_mod_cast hcard

end FrobMatChart

end MatrixType

/-! ### The queer type -/

section QueerType

variable (M u γ) in
/-- **A chart of the Frobenius superalgebra as the queer superalgebra `M_k ⊗ Cl_1`**: the pairs `(Y, Z)` stand
for `Y ⊗ 1 + Z ⊗ σ`, with the product `(Y Z' + Z Z', Y Z' + Z Y')`, the unit `(1, 0)`, the adjoint `(Y^†, Z^†)` and
the parity `(Y, -Z)`. -/
structure FrobQueerChart (k : ℕ) where
  Φ : (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) ≃ₗ[ℂ] (Fin n → ℂ)
  prod : ∀ Y Z Y' Z', M *ᵥ vecTensor (Φ (Y, Z)) (Φ (Y', Z')) = Φ (Y * Y' + Z * Z', Y * Z' + Z * Y')
  unit : Φ (1, 0) = u
  adj : ∀ Y Z, frobStar M u (Φ (Y, Z)) = Φ (Yᴴ, Zᴴ)
  parity : ∀ Y Z, γ *ᵥ Φ (Y, Z) = Φ (Y, -Z)

namespace FrobQueerChart

variable {k : ℕ} (C : FrobQueerChart M u γ k)

/-- The even part of the chart, `Y ↦ Φ (Y, 0)`. -/
def Ψ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (Fin n → ℂ) := C.Φ.toLinearMap ∘ₗ LinearMap.inl ℂ _ _

/-- The even matrix map is the matrix map on the even part. -/
theorem Ψ_apply (Y : Matrix (Fin k) (Fin k) ℂ) : C.Ψ Y = C.Φ (Y, 0) := rfl

/-- The counit on the even part, `Y ↦ ⟨u, Φ (Y, 0)⟩`. -/
def counit : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ where
  toFun Y := star u ⬝ᵥ C.Ψ Y
  map_add' X Y := by rw [map_add, dotProduct_add]
  map_smul' c X := by rw [map_smul, dotProduct_smul]; rfl

/-- The density of the counit on the even part. -/
def ρ : Matrix (Fin k) (Fin k) ℂ := density C.counit

/-- The trace of the density times a matrix is the counit applied to its even image. -/
theorem trace_ρ_mul (Y : Matrix (Fin k) (Fin k) ℂ) : (C.ρ * Y).trace = star u ⬝ᵥ C.Φ (Y, 0) :=
  trace_density_mul _ Y

/-- The counit vanishes on the images of odd matrices. -/
theorem counit_odd' (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) (Z : Matrix (Fin k) (Fin k) ℂ) :
    star u ⬝ᵥ C.Φ (0, Z) = 0 := by
  apply counit_odd hγh hγu
  rw [C.parity, show ((0 : Matrix (Fin k) (Fin k) ℂ), -Z) = -(0, Z) by simp, map_neg]

/-- The counit of the image of a pair of matrices is the counit of the image of its even part. -/
theorem counit_pair (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) (Y Z : Matrix (Fin k) (Fin k) ℂ) :
    star u ⬝ᵥ C.Φ (Y, Z) = (C.ρ * Y).trace := by
  rw [show (Y, Z) = (Y, 0) + (0, Z) by simp, map_add, dotProduct_add, C.counit_odd' hγh hγu, add_zero,
    C.trace_ρ_mul]

/-- For a special dagger Frobenius multiplication, the inner product of two images in the queer
    case is the trace pairing. -/
theorem inner_eq (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u)
    (A B Y Z : Matrix (Fin k) (Fin k) ℂ) :
    star (C.Φ (A, B)) ⬝ᵥ C.Φ (Y, Z) = (C.ρ * (Aᴴ * Y + Bᴴ * Z)).trace := by
  rw [← frob_form laws, C.adj, C.prod, C.counit_pair hγh hγu]

/-- For a special dagger Frobenius multiplication, the inner product of two even images is the
    trace pairing of the matrices. -/
theorem inner_Ψ (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u)
    (X Y : Matrix (Fin k) (Fin k) ℂ) : star (C.Ψ X) ⬝ᵥ C.Ψ Y = (C.ρ * (Xᴴ * Y)).trace := by
  rw [C.Ψ_apply, C.Ψ_apply, C.inner_eq laws hγh hγu, conjTranspose_zero, Matrix.zero_mul, add_zero]

/-- The even matrix map is injective. -/
theorem Ψ_eq_zero {X : Matrix (Fin k) (Fin k) ℂ} (h : C.Ψ X = 0) : X = 0 := by
  rw [C.Ψ_apply] at h
  exact congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff C.Φ).mp h)

/-- In the queer case, the density of a special dagger Frobenius multiplication is Hermitian. -/
theorem ρ_herm (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) :
    C.ρᴴ = C.ρ :=
  density_herm (Ψ := fun X => C.Ψ X) (C.inner_Ψ laws hγh hγu)

/-- The scalar `ρ` is invertible, for a self-adjoint grading fixing the unit. -/
theorem mul_inv (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) :
    C.ρ * C.ρ⁻¹ = 1 ∧ C.ρ⁻¹ * C.ρ = 1 :=
  density_mul_inv (Ψ := fun X => C.Ψ X) (C.inner_Ψ laws hγh hγu) fun _ => C.Ψ_eq_zero

/-- **The cup in the chart**: `M^† u = Σ_{ab} Φ (E_{ab}, 0) ⊗ Φ (ρ⁻¹ E_{ba}, 0) + Φ (0, E_{ab}) ⊗ Φ (0, ρ⁻¹ E_{ba})`. -/
theorem cup_eq (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u) :
    Mᴴ *ᵥ u = ∑ i : (Fin k × Fin k) ⊕ (Fin k × Fin k),
      vecTensor (Sum.elim (fun ab => C.Φ (single ab.1 ab.2 1, 0)) (fun ab => C.Φ (0, single ab.1 ab.2 1)) i)
        (Sum.elim (fun ab => C.Φ (C.ρ⁻¹ * single ab.2 ab.1 1, 0))
          (fun ab => C.Φ (0, C.ρ⁻¹ * single ab.2 ab.1 1)) i) := by
  have hρih : C.ρ⁻¹ᴴ = C.ρ⁻¹ := by rw [conjTranspose_nonsing_inv, C.ρ_herm laws hγh hγu]
  have hρi := (C.mul_inv laws hγh hγu).1
  refine cup_eq_sum_of_pairing _ _ fun x y => ?_
  obtain ⟨⟨X, X'⟩, rfl⟩ := C.Φ.surjective x
  obtain ⟨⟨Y, Y'⟩, rfl⟩ := C.Φ.surjective y
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, C.inner_eq laws hγh hγu, conjTranspose_mul, conjTranspose_single,
    star_one, hρih, conjTranspose_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [C.prod, C.counit_pair hγh hγu, Matrix.mul_add, trace_add, sum_trace_pairing _ _ X Y hρi,
    sum_trace_pairing _ _ X' Y' hρi]

/-- **The separability operator on the even part of the chart**: `Φ (X, 0) ↦ 2 Tr(X ρ⁻¹) u`. -/
theorem sepVec_even (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u)
    (X : Matrix (Fin k) (Fin k) ℂ) : sepVec M u γ (C.Φ (X, 0)) = (2 * (X * C.ρ⁻¹).trace) • u := by
  have hz : γ *ᵥ C.Φ (X, 0) = C.Φ (X, 0) := by rw [C.parity, neg_zero]
  have hs : ∑ ab : Fin k × Fin k, C.Φ (single ab.1 ab.2 1 * (X * (C.ρ⁻¹ * single ab.2 ab.1 1)), 0) =
      (X * C.ρ⁻¹).trace • u := by
    calc _ = C.Ψ (∑ ab : Fin k × Fin k, single ab.1 ab.2 1 * (X * C.ρ⁻¹) * single ab.2 ab.1 1) := by
          rw [map_sum]
          simp only [Ψ_apply, Matrix.mul_assoc]
      _ = (X * C.ρ⁻¹).trace • u := by rw [sum_single_mul_single, map_smul, Ψ_apply, C.unit]
  rw [sepVec_of_cup _ _ (C.cup_eq laws hγh hγu) hz, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, C.prod, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hs, ← two_smul ℂ, smul_smul]

include C in
/-- **The queer type is excluded**: a separability operator `z ↦ (⟨u, z⟩ / d²) u` on even vectors with
`‖u‖² = d²` would give `d² = 2 k²`. -/
theorem false_of_sep (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγh : γᴴ = γ) (hγu : γ *ᵥ u = u)
    {d : ℕ} (hd : 0 < d) (hnorm : star u ⬝ᵥ u = (d : ℂ) ^ 2)
    (hsep : ∀ z, γ *ᵥ z = z → sepVec M u γ z = ((star u ⬝ᵥ z) / (d : ℂ) ^ 2) • u) : False := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  have hu0 : u ≠ 0 := fun h => hd2 (by rw [← hnorm, h, dotProduct_zero])
  obtain ⟨hρi, -⟩ := C.mul_inv laws hγh hγu
  have htr : ∀ X, 2 * (X * C.ρ⁻¹).trace = (C.ρ * X).trace / (d : ℂ) ^ 2 := by
    intro X
    have hz : γ *ᵥ C.Φ (X, 0) = C.Φ (X, 0) := by rw [C.parity, neg_zero]
    have h := hsep _ hz
    rw [C.sepVec_even laws hγh hγu X, ← C.trace_ρ_mul] at h
    exact smul_left_injective ℂ hu0 h
  have hinv : C.ρ⁻¹ = (1 / (2 * (d : ℂ) ^ 2)) • C.ρ := by
    ext i j
    have h := htr (single j i 1)
    rw [trace_single_mul, trace_mul_comm, trace_single_mul, one_smul, one_smul] at h
    rw [Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h
  have hμ : ((Real.sqrt 2 * d : ℝ) : ℂ) ^ 2 = 2 * (d : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hsq : C.ρ * C.ρ = (((Real.sqrt 2 * d : ℝ) : ℂ) ^ 2) • 1 := by
    have h := hρi
    rw [hinv, Matrix.mul_smul] at h
    rw [hμ, ← h, smul_smul, mul_one_div_cancel (mul_ne_zero two_ne_zero hd2), one_smul]
  have hρ1 := density_eq_of_sq (Ψ := fun X => C.Ψ X) (C.inner_Ψ laws hγh hγu) (fun _ => C.Ψ_eq_zero)
    (by positivity) hsq
  have htrρ : C.ρ.trace = (d : ℂ) ^ 2 := by
    rw [← Matrix.mul_one C.ρ, C.trace_ρ_mul, C.unit, hnorm]
  rw [hρ1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htrρ
  have hreal : Real.sqrt 2 * d * k = (d : ℝ) ^ 2 := by exact_mod_cast htrρ
  have h2 : (2 : ℝ) * (k : ℝ) ^ 2 = (d : ℝ) ^ 2 := by
    have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e : ((d : ℝ) ^ 2) * (2 * (k : ℝ) ^ 2) = ((d : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
      calc ((d : ℝ) ^ 2) * (2 * (k : ℝ) ^ 2) = (Real.sqrt 2 * d * k) ^ 2 := by
            rw [mul_pow, mul_pow, hsq2]
            ring
        _ = ((d : ℝ) ^ 2) * (d : ℝ) ^ 2 := by rw [hreal]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hdr) e
  have hnat : d ^ 2 = 2 * k ^ 2 := by exact_mod_cast h2.symm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk] at hnat
    simp at hnat
    omega
  · exact Evaluation.Odd.Matching.sq_ne_two_mul_sq hk hnat

end FrobQueerChart

end QueerType

/-! ### The charts from the graded classification -/

/-- The Pauli matrix with zero diagonal squares to the identity. -/
theorem sigma_mul_self : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrix with zero diagonal is Hermitian. -/
theorem sigma_conjTranspose : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The queer map sends a pair of matrices to the Kronecker sum with the identity and with the
    Pauli matrix. -/
theorem queerMap_apply (k m : ℕ) (Y Z : Matrix (Fin k) (Fin k) ℂ) :
    queerMap k m (Y, Z) = (Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + Z ⊗ₖ !![0, 1; 1, 0]) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ) := rfl

/-- The queer map is multiplicative for the queer product of pairs. -/
theorem queerMap_mul (k m : ℕ) (Y Z Y' Z' : Matrix (Fin k) (Fin k) ℂ) :
    queerMap k m (Y, Z) * queerMap k m (Y', Z') = queerMap k m (Y * Y' + Z * Z', Y * Z' + Z * Y') := by
  rw [queerMap_apply, queerMap_apply, queerMap_apply, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, sigma_mul_self,
    add_kronecker]
  abel

/-- The queer map sends the unit pair to the identity. -/
theorem queerMap_one (k m : ℕ) : queerMap k m (1, 0) = 1 := by
  rw [queerMap_apply, zero_kronecker, add_zero, one_kronecker_one, one_kronecker_one]

/-- The queer map commutes with conjugate transposes. -/
theorem queerMap_conjTranspose (k m : ℕ) (Y Z : Matrix (Fin k) (Fin k) ℂ) :
    (queerMap k m (Y, Z))ᴴ = queerMap k m (Yᴴ, Zᴴ) := by
  rw [queerMap_apply, queerMap_apply, conjTranspose_kronecker, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, sigma_conjTranspose]

/-- Conjugating the image of the queer map by the grading operator negates its odd part. -/
theorem queerMap_conj (k m : ℕ) (parM : Fin m → ZMod 2) (Y Z : Matrix (Fin k) (Fin k) ℂ) :
    gradingOp (fun j : (Fin k × Fin 2) × Fin m => ((j.1.2 : ℕ) : ZMod 2) + parM j.2) * queerMap k m (Y, Z) *
        gradingOp (fun j : (Fin k × Fin 2) × Fin m => ((j.1.2 : ℕ) : ZMod 2) + parM j.2) =
      queerMap k m (Y, -Z) := by
  ext ⟨⟨i, a⟩, r⟩ ⟨⟨j, b⟩, s⟩
  rw [gradingOp_conj_apply, queerMap_apply, queerMap_apply]
  simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.neg_apply]
  by_cases hrs : r = s
  · subst hrs
    have hr : ((a : ℕ) : ZMod 2) + parM r + (((b : ℕ) : ZMod 2) + parM r) =
        ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) := by
      ring_nf
      rw [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
    rw [hr]
    fin_cases a <;> fin_cases b <;> simp [sgn_zero, sgn_one, show (1 + 1 : ZMod 2) = 0 by decide]
  · simp [Matrix.one_apply, hrs]

/-- **A faithful representation with range the matrix model gives a matrix chart.** -/
theorem nonempty_frobMatChart {P : Type} [Fintype P] [DecidableEq P] (parP : P → ZMod 2) {m : ℕ} (hm : 0 < m)
    (parM : Fin m → ZMod 2) {L : (Fin n → ℂ) →ₗ[ℂ] Matrix (P × Fin m) (P × Fin m) ℂ}
    (h : FrobRep M u γ (gradingOp parP ⊗ₖ gradingOp parM) L)
    (hR : LinearMap.range L = LinearMap.range (krOne P m)) : Nonempty (FrobMatChart M u γ parP) := by
  have hk := krOne_injective P hm
  let Φ : Matrix P P ℂ ≃ₗ[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjective _ hk).trans
    ((LinearEquiv.ofEq _ _ hR.symm).trans (LinearEquiv.ofInjective _ h.inj).symm)
  have hΦ : ∀ y, L (Φ y) = krOne P m y := by
    intro y
    exact congrArg Subtype.val ((LinearEquiv.ofInjective L h.inj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hR.symm) ((LinearEquiv.ofInjective _ hk) y)))
  refine ⟨⟨Φ, fun X Y => h.inj ?_, h.inj ?_, fun X => h.inj ?_, fun X => h.inj ?_⟩⟩
  · rw [h.mul, hΦ, hΦ, hΦ, krOne_apply, krOne_apply, krOne_apply, ← mul_kronecker_mul, Matrix.mul_one]
  · rw [hΦ, h.one, krOne_apply, one_kronecker_one]
  · rw [h.star, hΦ, hΦ, krOne_apply, krOne_apply, conjTranspose_kronecker, conjTranspose_one]
  · rw [← h.even, hΦ, hΦ, krOne_apply, krOne_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      gradingOp_mul_self]

/-- **A faithful representation with range the queer model gives a queer chart.** -/
theorem nonempty_frobQueerChart {k m : ℕ} (hm : 0 < m) (parM : Fin m → ZMod 2)
    {L : (Fin n → ℂ) →ₗ[ℂ] Matrix ((Fin k × Fin 2) × Fin m) ((Fin k × Fin 2) × Fin m) ℂ}
    (h : FrobRep M u γ (gradingOp (fun j : (Fin k × Fin 2) × Fin m => ((j.1.2 : ℕ) : ZMod 2) + parM j.2)) L)
    (hR : LinearMap.range L = LinearMap.range (queerMap k m)) : Nonempty (FrobQueerChart M u γ k) := by
  have hq := queerMap_injective k hm
  let Φ : (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofInjective _ hq).trans ((LinearEquiv.ofEq _ _ hR.symm).trans (LinearEquiv.ofInjective _ h.inj).symm)
  have hΦ : ∀ y, L (Φ y) = queerMap k m y := by
    intro y
    exact congrArg Subtype.val ((LinearEquiv.ofInjective L h.inj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hR.symm) ((LinearEquiv.ofInjective _ hq) y)))
  refine ⟨⟨Φ, fun Y Z Y' Z' => h.inj ?_, h.inj ?_, fun Y Z => h.inj ?_, fun Y Z => h.inj ?_⟩⟩
  · rw [h.mul, hΦ, hΦ, hΦ, queerMap_mul]
  · rw [hΦ, h.one, queerMap_one]
  · rw [h.star, hΦ, hΦ, queerMap_conjTranspose]
  · rw [← h.even, hΦ, hΦ, queerMap_conj]

/-! ### The theorem -/

/-- **A special dagger Frobenius superalgebra whose separability operator is `z ↦ (⟨u, z⟩ / d²) u`, with
`‖u‖² = d²`, has dimension `d²`** (for Lemma 15.17): it is graded-simple, of matrix type `End(ℂ^d)`. -/
theorem card_eq_sq_of_sep (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1) (hγγ : γ * γ = 1) (hγh : γᴴ = γ)
    (hγM : γ * M = M * (γ ⊗ₖ γ)) (hγu : γ *ᵥ u = u) {d : ℕ} (hd : 0 < d) (hnorm : star u ⬝ᵥ u = (d : ℂ) ^ 2)
    (hsep : ∀ z, sepVec M u γ z = ((star u ⬝ᵥ z) / (d : ℂ) ^ 2) • u) : n = d ^ 2 := by
  have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd.ne')
  have hu0 : u ≠ 0 := fun h => hd2 (by rw [← hnorm, h, dotProduct_zero])
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hu0 (by subst h; exact Subsingleton.elim _ _)
  obtain ⟨V, par0, Viso, Vco, Vγ⟩ := exists_homogeneousBasis γ hγγ hγh
  have h0 : FrobRep M u γ (gradingOp par0) (conjL V (leftL M)) :=
    (frobRep_left laws hγγ hγM).conj V Viso Vco Vγ
  have hrange : ∀ {n' : Type} [Fintype n'] (W : Matrix (Fin n) n' ℂ),
      Set.range (conjL W (conjL V (leftL M))) =
        (fun x => Wᴴ * x * W) '' ((imageFrob par0 h0).carrier : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    intro n' _ W
    rw [imageFrob_carrier, ← Set.range_comp]
    rfl
  rcases graded_classification par0 (imageFrob par0 h0) (imageFrob_gradedSimple laws hγγ hsep par0 h0) with
    ⟨p, q, m, parM, W, W1, W2, W3, W4⟩ | ⟨k, m, parM, W, W1, W2, W3, W4⟩
  · have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hG : gradingOp (fun j : (Fin p ⊕ Fin q) × Fin m =>
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) j.1 + parM j.2) =
        gradingOp (Sum.elim (fun _ : Fin p => (0 : ZMod 2)) (fun _ : Fin q => 1)) ⊗ₖ gradingOp parM := by
      rw [gradingOp, gradingOp, gradingOp, diagonal_kronecker_diagonal]
      congr 1
      funext j
      exact sgn_add _ _
    rw [hG] at h1
    have hcard := card_eq_of_unitary W W1 W2
    have hm : 0 < m := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard
        omega
      · exact h
    obtain ⟨C⟩ := nonempty_frobMatChart _ hm parM h1 (by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
      ext x
      simp [matrixModel, krOne_apply, eq_comm])
    have hP := C.card_eq laws hγh hγu hd hnorm fun z _ => hsep z
    have hdim := C.Φ.finrank_eq
    rw [Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, mul_one, hP] at hdim
    rw [← hdim, sq]
  · exfalso
    have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hcard := card_eq_of_unitary W W1 W2
    have hm : 0 < m := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard
        omega
      · exact h
    obtain ⟨C⟩ := nonempty_frobQueerChart hm parM h1 (by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
      ext x
      simp [queerModel, queerMap, eq_comm])
    exact C.false_of_sep laws hγh hγu hd hnorm fun z _ => hsep z

end SymPlGH.Algebra.SuperStar
