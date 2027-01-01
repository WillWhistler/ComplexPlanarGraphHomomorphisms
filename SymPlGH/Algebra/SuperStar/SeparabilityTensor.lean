module

public import SymPlGH.Algebra.SuperStar.Chart

/-!
# The separability tensor and graded simplicity (Lemmas 15.21 and 15.17)

See Lemmas 15.21 and 15.17.

The cup of `A` is `m^† u = ∑_i e_i ⊗ e_i^*` (`cupVec`), and its image under the chart is the
separability operator `sep = ∑_i Φ(e_i, e_i^*)`, `z ↦ ∑ ± e_i z e_i^*`. It is built from the product,
the unit, the adjoint and the symmetry only, so a functor carrying these carries it.

* `cup_move`: a matrix `M` on the first leg of the cup equals `sstar ∘ Mᴴ ∘ sstar` on the second;
* `cup_flip`: the cup is symmetric;
* `sep_supercentral`: every `sep z` is supercentral; `sep_conjTranspose`: `sep` is self-adjoint;
* `gradedSimple_iff_sep`: **`A` is graded-simple exactly when `sep` is a multiple of the rank-one map
  `u uᴴ`** (the projection onto the unit line, up to a scalar). This single equation is the form in
  which graded simplicity is transported (Section 15: `H_Y` is graded-simple in every verifying
  component under `p`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators ComplexOrder

namespace FinSuperStarAlgebra

variable (A : FinSuperStarAlgebra)

/-- The cup `m^† u = ∑_i e_i ⊗ e_i^*` in the coordinates of `A ⊗ A`. -/
def cupVec : Fin A.N × Fin A.N → ℂ := fun ij => A.sstar (Pi.single ij.1 1) ij.2

/-- The separability operator `z ↦ ∑_i (-1)^{|e_i||z|} e_i z e_i^*`. -/
def sep : Matrix (Fin A.N) (Fin A.N) ℂ :=
  ∑ i, (regular A).Φ (Pi.single i 1) (A.sstar (Pi.single i 1))

/-- The chart as a bilinear map. -/
def ΦBil : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) →ₗ[ℂ] Matrix (Fin A.N) (Fin A.N) ℂ :=
  LinearMap.mk₂ ℂ (regular A).Φ GradedStarBimodule.Φ_add_left GradedStarBimodule.Φ_smul_left
    GradedStarBimodule.Φ_add_right GradedStarBimodule.Φ_smul_right

variable {A}

/-- The bilinear action map is the action map of the regular bimodule. -/
theorem ΦBil_apply (a b : Fin A.N → ℂ) : A.ΦBil a b = (regular A).Φ a b := rfl

/-- Every vector is the sum of its coordinates times the standard basis vectors. -/
theorem vec_eq_sum_single {n : ℕ} (x : Fin n → ℂ) : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℂ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

/-- A matrix applied to a standard basis vector is the combination of basis vectors with the
    entries of the corresponding column. -/
theorem mulVec_single_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    M *ᵥ Pi.single i 1 = ∑ j, M j i • (Pi.single j 1 : Fin n → ℂ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply, mulVec, dotProduct]

/-- The super star commutes with taking even parts. -/
theorem sstar_ev (x : Fin A.N → ℂ) : A.sstar (A.ev x) = A.ev (A.sstar x) := by
  rw [ev, ev, sstar_smul, sstar_add, ← γ_sstar]; simp

/-- The super star is additive on differences. -/
theorem sstar_sub' (a b : Fin A.N → ℂ) : A.sstar (a - b) = A.sstar a - A.sstar b := by
  rw [eq_sub_iff_add_eq, ← sstar_add, sub_add_cancel]

/-- The odd part is the element minus its even part. -/
theorem od_eq (x : Fin A.N → ℂ) : A.od x = x - A.ev x := by
  rw [eq_sub_iff_add_eq, add_comm, ev_add_od]

/-- The super star commutes with taking odd parts. -/
theorem sstar_od (x : Fin A.N → ℂ) : A.sstar (A.od x) = A.od (A.sstar x) := by
  rw [od_eq, od_eq, sstar_sub', sstar_ev]

/-- **Moving a matrix across the cup**: `(M ⊗ 1) cup = (1 ⊗ sstar Mᴴ sstar) cup`. -/
theorem cup_move {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) →ₗ[ℂ] V) (M : Matrix (Fin A.N) (Fin A.N) ℂ) :
    ∑ i, G (M *ᵥ Pi.single i 1) (A.sstar (Pi.single i 1)) =
      ∑ i, G (Pi.single i 1) (A.sstar (Mᴴ *ᵥ Pi.single i 1)) := by
  have hH : ∀ j, A.sstar (Mᴴ *ᵥ Pi.single j 1) = ∑ i, M j i • A.sstar (Pi.single i 1) := by
    intro j
    rw [mulVec_single_eq_sum, sstar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sstar_smul, conjTranspose_apply, _root_.star_star]
  simp_rw [mulVec_single_eq_sum M, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, hH, map_sum, map_smul]
  rw [Finset.sum_comm]

/-- **The cup is symmetric**: `∑ e_i^* ⊗ e_i = ∑ e_i ⊗ e_i^*`. -/
theorem cup_flip {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) →ₗ[ℂ] V) :
    ∑ i, G (A.sstar (Pi.single i 1)) (Pi.single i 1) =
      ∑ i, G (Pi.single i 1) (A.sstar (Pi.single i 1)) := by
  have coeff : ∀ i j, A.sstar (Pi.single i 1) j = A.sstar (Pi.single j 1) i := by
    intro i j
    have h1 : A.sstar (Pi.single i 1) j = inner (Pi.single j 1) (A.sstar (Pi.single i 1)) := by
      simp [inner, dotProduct, Pi.single_apply]
    have h2 : A.sstar (Pi.single j 1) i = inner (Pi.single i 1) (A.sstar (Pi.single j 1)) := by
      simp [inner, dotProduct, Pi.single_apply]
    rw [h1, h2]
    conv_lhs => rw [← sstar_sstar (A := A) (Pi.single j 1)]
    rw [inner_sstar]
  have hexp : ∀ j, A.sstar (Pi.single j 1) = ∑ i, A.sstar (Pi.single i 1) j • Pi.single i 1 := by
    intro j
    conv_lhs => rw [vec_eq_sum_single (A.sstar (Pi.single j 1))]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff]
  conv_lhs => rw [show (fun i => G (A.sstar (Pi.single i 1)) (Pi.single i 1)) =
    fun i => G (∑ j, A.sstar (Pi.single i 1) j • Pi.single j 1) (Pi.single i 1) from
      funext fun i => by rw [← vec_eq_sum_single]]
  simp_rw [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hexp j, map_sum]
  simp_rw [map_smul]

/-! ### The products with the separability operator -/

/-- Left multiplication by `y` composed with the regular action map multiplies its first argument
    by `y`. -/
theorem leftMat_mul_Φ (y a b : Fin A.N → ℂ) :
    A.leftMat y * (regular A).Φ a b = (regular A).Φ (A.mul y a) b := by
  have h := (regular A).left_mul y a
  change A.leftMat (A.mul y a) = A.leftMat y * A.leftMat a at h
  rw [regular_Φ, regular_Φ, h, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

/-- Right multiplication by an even `y` composed with the regular action map multiplies its second
    argument by `y`. -/
theorem rightMat_mul_Φ_even {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (a b : Fin A.N → ℂ) :
    A.rightMat y * (regular A).Φ a b = (regular A).Φ a (A.mul b y) := by
  have hm : ∀ p, A.rightMat y * A.rightMat p = A.rightMat (A.mul p y) := fun p =>
    ((regular A).right_mul p y).symm
  have hc : ∀ p, A.rightMat y * A.leftMat p = A.leftMat p * A.rightMat y := fun p =>
    ((regular A).comm p y).symm
  have e1 : A.ev (A.mul b y) = A.mul (A.ev b) y := by
    rw [ev_mul, ev_of_even hy, od_of_even hy, mul_zero, add_zero]
  have e2 : A.od (A.mul b y) = A.mul (A.od b) y := by
    rw [od_mul, ev_of_even hy, od_of_even hy, mul_zero, zero_add]
  rw [regular_Φ, regular_Φ, e1, e2, Matrix.mul_add, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (A.leftMat a), hm]

/-- For odd `y`, right multiplication by `y` after the grading, composed with the regular action
    map at `a, b`, is the regular action map at `γ a, γ b * y`. -/
theorem rightMat_γ_mul_Φ_odd {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = -y) (a b : Fin A.N → ℂ) :
    A.rightMat y * A.γ * (regular A).Φ a b = (regular A).Φ (A.γ *ᵥ a) (A.mul (A.γ *ᵥ b) y) := by
  have e1 : A.ev (A.mul (A.γ *ᵥ b) y) = -A.mul (A.od b) y := by
    rw [ev_mul, ev_γ, od_γ, ev_of_odd hy, od_of_odd hy, mul_zero, zero_add, neg_mul]
  have e2 : A.od (A.mul (A.γ *ᵥ b) y) = A.mul (A.ev b) y := by
    rw [od_mul, ev_γ, od_γ, ev_of_odd hy, od_of_odd hy, mul_zero, add_zero]
  refine mat_ext_mulVec fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, regular_Φ_mulVec, regular_Φ_mulVec, rightMat_mulVec, e1,
    e2, mulVec_add, γ_mul, γ_mul, γ_mul, γ_mul, γ_ev, γ_od, γ_γ]
  simp only [add_mul, mul_neg, neg_mul, mul_assoc']
  abel

/-- `L_y sep = ∑ Φ(e_i, e_i^* y)`. -/
theorem leftMat_mul_sep (y : Fin A.N → ℂ) :
    A.leftMat y * A.sep = ∑ i, (regular A).Φ (Pi.single i 1) (A.mul (A.sstar (Pi.single i 1)) y) := by
  rw [sep, Matrix.mul_sum]
  have h1 : ∀ i, A.leftMat y * (regular A).Φ (Pi.single i 1) (A.sstar (Pi.single i 1)) =
      A.ΦBil (A.leftMat y *ᵥ Pi.single i 1) (A.sstar (Pi.single i 1)) := fun i => by
    rw [ΦBil_apply, leftMat_mulVec, leftMat_mul_Φ]
  rw [Finset.sum_congr rfl fun i _ => h1 i, cup_move]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← leftMat_star, leftMat_mulVec, sstar_mul, sstar_sstar]; rfl

/-- The separability element supercommutes with even elements. -/
theorem sep_supercentral_even {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) :
    A.leftMat y * A.sep = A.rightMat y * A.sep := by
  rw [leftMat_mul_sep, sep, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (rightMat_mul_Φ_even hy _ _).symm

/-- The separability element supercommutes with odd elements, with the grading sign. -/
theorem sep_supercentral_odd {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = -y) :
    A.leftMat y * A.sep = A.rightMat y * A.γ * A.sep := by
  rw [leftMat_mul_sep, sep, Matrix.mul_sum]
  let G : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) →ₗ[ℂ] Matrix (Fin A.N) (Fin A.N) ℂ :=
    A.ΦBil.compl₂ ((A.rightMulLin y).comp (Matrix.toLin' A.γ))
  have hG : ∀ a b, G a b = (regular A).Φ a (A.mul (A.γ *ᵥ b) y) := fun a b => by
    simp only [G, LinearMap.compl₂_apply, LinearMap.comp_apply, Matrix.toLin'_apply, ΦBil_apply]
    rfl
  have h2 : ∀ i, A.rightMat y * A.γ * (regular A).Φ (Pi.single i 1) (A.sstar (Pi.single i 1)) =
      G (A.γ *ᵥ Pi.single i 1) (A.sstar (Pi.single i 1)) := fun i => by
    rw [hG, rightMat_γ_mul_Φ_odd hy]
  rw [Finset.sum_congr rfl fun i _ => h2 i, cup_move, A.γ_herm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG, ← γ_sstar, γ_γ]

/-- **Every `sep z` is supercentral.** -/
theorem sep_supercentral (z : Fin A.N → ℂ) :
    (∀ y, A.γ *ᵥ y = y → A.mul y (A.sep *ᵥ z) = A.mul (A.sep *ᵥ z) y) ∧
      (∀ y, A.γ *ᵥ y = -y → A.mul y (A.sep *ᵥ z) = A.mul (A.γ *ᵥ (A.sep *ᵥ z)) y) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [← leftMat_mulVec, ← rightMat_mulVec, mulVec_mulVec, mulVec_mulVec, sep_supercentral_even hy]
  · rw [← leftMat_mulVec, ← rightMat_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      sep_supercentral_odd hy]

/-- **`sep` is self-adjoint.** -/
theorem sep_conjTranspose : A.sepᴴ = A.sep := by
  let evL : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) := ⟨⟨A.ev, ev_add⟩, ev_smul⟩
  let odL : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) := ⟨⟨A.od, od_add⟩, od_smul⟩
  let G := A.ΦBil.compl₂ evL + (A.ΦBil.comp (Matrix.toLin' A.γ)).compl₂ (-odL)
  let G' := A.ΦBil.compl₂ (-odL)
  have hG : ∀ a b, G a b = (regular A).Φ a (A.ev b) + (regular A).Φ (A.γ *ᵥ a) (-A.od b) :=
    fun a b => by
      simp only [G, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Matrix.toLin'_apply, ΦBil_apply, LinearMap.neg_apply]
      rfl
  have hG' : ∀ a b, G' a b = (regular A).Φ a (-A.od b) := fun a b => by
    simp only [G', LinearMap.compl₂_apply, ΦBil_apply, LinearMap.neg_apply]
    rfl
  have step1 : A.sepᴴ = ∑ i, G (A.sstar (Pi.single i 1)) (Pi.single i 1) := by
    rw [sep, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG, GradedStarBimodule.Φ_star, sstar_ev, sstar_od, sstar_sstar]
  have step2 : ∑ i, G (Pi.single i 1) (A.sstar (Pi.single i 1)) =
      ∑ i, (regular A).Φ (Pi.single i 1) (A.ev (A.sstar (Pi.single i 1))) +
        ∑ i, G' (A.γ *ᵥ Pi.single i 1) (A.sstar (Pi.single i 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hG, hG']
  have step3 : ∑ i, G' (A.γ *ᵥ Pi.single i 1) (A.sstar (Pi.single i 1)) =
      ∑ i, (regular A).Φ (Pi.single i 1) (A.od (A.sstar (Pi.single i 1))) := by
    rw [cup_move, A.γ_herm]
    exact Finset.sum_congr rfl fun i _ => by rw [hG', ← γ_sstar, od_γ, neg_neg]
  rw [step1, cup_flip, step2, step3, ← Finset.sum_add_distrib, sep]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← GradedStarBimodule.Φ_add_right, ev_add_od]

/-! ### Graded simplicity is the rank-one separability operator -/

/-- The regular action map of `a, b` applied to a supercentral element `t` gives `a * (b * t)`. -/
theorem Φ_mulVec_supercentral {t : Fin A.N → ℂ}
    (he : ∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y)
    (ho : ∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y) (a b : Fin A.N → ℂ) :
    (regular A).Φ a b *ᵥ t = A.mul a (A.mul b t) := by
  rw [regular_Φ_mulVec, ← he _ (γ_ev b), ← ho _ (γ_od b), ← mul_add, ← add_mul, ev_add_od]

/-- If `t` commutes with every even vector and supercommutes with every odd vector, the
    separability tensor sends `t` to `(∑ i, eᵢ · eᵢ*) · t`. -/
theorem sep_mulVec_supercentral {t : Fin A.N → ℂ}
    (he : ∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y)
    (ho : ∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y) :
    A.sep *ᵥ t = A.mul (∑ i, A.mul (Pi.single i 1) (A.sstar (Pi.single i 1))) t := by
  rw [sep, Matrix.sum_mulVec, sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Φ_mulVec_supercentral he ho, mul_assoc']

/-- The trace of a basis vector times its super star is one. -/
theorem τ_mul_sstar_single (i : Fin A.N) :
    A.τ (A.mul (Pi.single i 1) (A.sstar (Pi.single i 1))) = 1 := by
  conv_lhs => rw [← sstar_sstar (A := A) (Pi.single i 1)]
  rw [τ_form, sstar_sstar, inner_sstar]
  simp [inner, dotProduct, Pi.single_apply]

/-- The rank-one matrix built from the unit sends `z` to its trace times the unit. -/
theorem rankOne_mulVec (z : Fin A.N → ℂ) : vecMulVec A.u (star A.u) *ᵥ z = A.τ z • A.u := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, τ, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The unit of a nonzero finite `*`-superalgebra is nonzero. -/
theorem u_ne_zero (hN : A.N ≠ 0) : A.u ≠ 0 := by
  intro h
  have i : Fin A.N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have := congrFun (A.mul_one' (Pi.single i 1)) i
  rw [h, mul_zero] at this
  simp at this

/-- **(Lemmas 15.21 and 15.17)**: `A` is graded-simple exactly when its separability operator is a
multiple of `u uᴴ`, the projection onto the unit line up to a scalar. -/
theorem gradedSimple_iff_sep :
    A.GradedSimple ↔ ∃ c : ℂ, A.sep = c • vecMulVec A.u (star A.u) := by
  constructor
  · intro hA
    have hS := supercentreScalar_of_gradedSimple hA
    by_cases hN : A.N = 0
    · refine ⟨0, ?_⟩
      ext i
      exact absurd i.isLt (by omega)
    have hu := u_ne_zero hN
    choose f hf using fun z => hS _ (sep_supercentral z).1 (sep_supercentral z).2
    have uu : inner A.u A.u ≠ 0 := fun h => hu (dotProduct_star_self_eq_zero.mp h)
    have key : ∀ z, f z * inner A.u A.u = star (f A.u) * A.τ z := by
      intro z
      have h1 : inner A.u (A.sep *ᵥ z) = f z * inner A.u A.u := by
        rw [hf, inner, inner, dotProduct_smul, smul_eq_mul]
      have h2 : inner A.u (A.sep *ᵥ z) = star (f A.u) * A.τ z := by
        conv_lhs => rw [← sep_conjTranspose (A := A)]
        rw [inner_conjTranspose_mulVec, hf, inner, star_smul, smul_dotProduct, smul_eq_mul]
        rfl
      rw [← h1, h2]
    refine ⟨star (f A.u) / inner A.u A.u, mat_ext_mulVec fun z => ?_⟩
    rw [smul_mulVec, rankOne_mulVec, hf, smul_smul]
    congr 1
    field_simp
    rw [key]
  · rintro ⟨c, hc⟩
    refine gradedSimple_iff_supercentreScalar.mpr fun t he ho => ?_
    by_cases hN : A.N = 0
    · refine ⟨0, funext fun i => absurd i.isLt (by omega)⟩
    set K := ∑ i, A.mul (Pi.single i 1) (A.sstar (Pi.single i 1)) with hKdef
    have ue : ∀ y, A.γ *ᵥ y = y → A.mul y A.u = A.mul A.u y := fun y _ => by
      rw [one_mul', mul_one']
    have uo : ∀ y, A.γ *ᵥ y = -y → A.mul y A.u = A.mul (A.γ *ᵥ A.u) y := fun y _ => by
      rw [γ_u, one_mul', mul_one']
    have hK : K = (c * A.τ A.u) • A.u := by
      have := sep_mulVec_supercentral ue uo
      rw [mul_one', hc, smul_mulVec, rankOne_mulVec, smul_smul] at this
      exact this.symm
    have ht := sep_mulVec_supercentral he ho
    rw [← hKdef, hc, smul_mulVec, rankOne_mulVec, smul_smul, hK, smul_mul, one_mul'] at ht
    have τK : A.τ K = A.N := by
      rw [hKdef, τ_sum]
      simp [τ_mul_sstar_single]
    have hne : c * A.τ A.u ≠ 0 := by
      intro h0
      rw [hK, h0, zero_smul] at τK
      simp [τ] at τK
      exact hN (by exact_mod_cast τK.symm)
    refine ⟨(c * A.τ A.u)⁻¹ * (c * A.τ t), ?_⟩
    rw [← smul_smul, ht, smul_smul, inv_mul_cancel₀ hne, one_smul]

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
