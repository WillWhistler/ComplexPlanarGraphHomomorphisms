module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportDimReading
public import SymPlGH.Evaluation.Odd.Record.VerLetterLaws
public import SymPlGH.Evaluation.Odd.Record.StandardBends
public import SymPlGH.Evaluation.Odd.Record.Support.SupportSepReading
public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the supports from a chart onto a block

See Lemma 15.17.

A graded-simple finite `*`-superalgebra `B` with standard trace (`τ(1)² = dim B`) has standard loops: the product
followed by its adjoint is `τ(1)` times the identity (`FinSuperStarAlgebra.m_mul_conjTranspose_m`). The operator
`m mᴴ` commutes with the left and right multiplications and with the parity (the coordinates are orthonormal for
the trace form), so it is the multiplication by an even central element, a scalar by graded simplicity; its value
is read off `⟨1, m mᴴ 1⟩ = Σ_{ij} |τ(e_i e_j)|² = dim B`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open _root_.Matrix SymPlGH.Evaluation.Symmetric
open scoped Kronecker

variable {B : FinSuperStarAlgebra}

/-- The product intertwines left multiplication tensored with the identity. -/
theorem m_mul_leftMat_kron (x : Fin B.N → ℂ) :
    B.m * (B.leftMat x ⊗ₖ (1 : Matrix (Fin B.N) (Fin B.N) ℂ)) = B.leftMat x * B.m := by
  apply mat_ext_vecTensor
  intro a b
  rw [← mulVec_mulVec, kron_mulVec_vecTensor, one_mulVec, ← mulVec_mulVec]
  change B.mul (B.leftMat x *ᵥ a) b = B.leftMat x *ᵥ B.mul a b
  rw [leftMat_mulVec, leftMat_mulVec]
  exact B.mul_assoc' x a b

/-- The product intertwines the identity tensored with right multiplication. -/
theorem m_mul_rightMat_kron (y : Fin B.N → ℂ) :
    B.m * ((1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B.rightMat y) = B.rightMat y * B.m := by
  apply mat_ext_vecTensor
  intro a b
  rw [← mulVec_mulVec, kron_mulVec_vecTensor, one_mulVec, ← mulVec_mulVec]
  change B.mul a (B.rightMat y *ᵥ b) = B.rightMat y *ᵥ B.mul a b
  rw [rightMat_mulVec, rightMat_mulVec]
  exact (B.mul_assoc' a b y).symm

/-- The product intertwines `γ ⊗ γ` and `γ`. -/
theorem γ_mul_m : B.γ * B.m = B.m * (B.γ ⊗ₖ B.γ) := by
  apply mat_ext_vecTensor
  intro a b
  rw [← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_vecTensor]
  exact B.γ_mul a b

/-- The coproduct intertwines left multiplication with left multiplication tensored with the
identity. -/
theorem mH_mul_leftMat (x : Fin B.N → ℂ) :
    B.mᴴ * B.leftMat x = (B.leftMat x ⊗ₖ (1 : Matrix (Fin B.N) (Fin B.N) ℂ)) * B.mᴴ := by
  have h := congrArg conjTranspose (m_mul_leftMat_kron (B := B) (B.sstar x))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, leftMat_star,
    conjTranspose_conjTranspose] at h
  exact h.symm

/-- The coproduct intertwines right multiplication with the identity tensored with right
multiplication. -/
theorem mH_mul_rightMat (y : Fin B.N → ℂ) :
    B.mᴴ * B.rightMat y = ((1 : Matrix (Fin B.N) (Fin B.N) ℂ) ⊗ₖ B.rightMat y) * B.mᴴ := by
  have h := congrArg conjTranspose (m_mul_rightMat_kron (B := B) (B.sstar y))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, rightMat_star,
    conjTranspose_conjTranspose] at h
  exact h.symm

/-- The coproduct intertwines `γ` and `γ ⊗ γ`. -/
theorem mH_mul_γ : B.mᴴ * B.γ = (B.γ ⊗ₖ B.γ) * B.mᴴ := by
  have h := congrArg conjTranspose (γ_mul_m (B := B))
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, B.γ_herm] at h
  exact h

/-- The Gram operator `m mᴴ` commutes with left multiplications. -/
theorem gram_mul_leftMat (x : Fin B.N → ℂ) : B.m * B.mᴴ * B.leftMat x = B.leftMat x * (B.m * B.mᴴ) := by
  rw [Matrix.mul_assoc, mH_mul_leftMat, ← Matrix.mul_assoc, m_mul_leftMat_kron, Matrix.mul_assoc]

/-- The Gram operator `m mᴴ` commutes with right multiplications. -/
theorem gram_mul_rightMat (y : Fin B.N → ℂ) : B.m * B.mᴴ * B.rightMat y = B.rightMat y * (B.m * B.mᴴ) := by
  rw [Matrix.mul_assoc, mH_mul_rightMat, ← Matrix.mul_assoc, m_mul_rightMat_kron, Matrix.mul_assoc]

/-- The Gram operator `m mᴴ` commutes with `γ`. -/
theorem gram_mul_γ : B.m * B.mᴴ * B.γ = B.γ * (B.m * B.mᴴ) := by
  rw [Matrix.mul_assoc, mH_mul_γ, ← Matrix.mul_assoc, ← γ_mul_m, Matrix.mul_assoc]

/-- **The product followed by its adjoint is a scalar** on a graded-simple algebra. -/
theorem exists_gram_eq_smul (hB : B.GradedSimple) : ∃ c : ℂ, B.m * B.mᴴ = c • 1 := by
  set T := B.m * B.mᴴ with hT
  set g := T *ᵥ B.u with hg
  have hL : ∀ z, T *ᵥ z = B.mul z g := fun z => by
    conv_lhs => rw [← B.mul_one' z, ← leftMat_mulVec]
    rw [mulVec_mulVec, hT, gram_mul_leftMat, ← mulVec_mulVec, leftMat_mulVec]
  have hR : ∀ z, T *ᵥ z = B.mul g z := fun z => by
    conv_lhs => rw [← B.one_mul' z, ← rightMat_mulVec]
    rw [mulVec_mulVec, hT, gram_mul_rightMat, ← mulVec_mulVec, rightMat_mulVec]
  have hγg : B.γ *ᵥ g = g := by
    rw [hg, mulVec_mulVec, hT, ← gram_mul_γ, ← mulVec_mulVec, γ_u]
  obtain ⟨c, hc⟩ := eq_smul_unit_of_supercentral hB (fun y _ => (hL y).symm.trans (hR y))
    (fun y _ => by rw [hγg]; exact (hL y).symm.trans (hR y))
  refine ⟨c, mat_ext_mulVec fun z => ?_⟩
  rw [hL, hc, B.mul_smul, B.mul_one', _root_.Matrix.smul_mulVec, one_mulVec]

/-- The coproduct of the unit vector at `(i, j)` is the trace of the product of the basis vectors.
-/
theorem mH_u_apply (i j : Fin B.N) :
    (B.mᴴ *ᵥ B.u) (i, j) = star (B.τ (B.mul (Pi.single i 1) (Pi.single j 1))) := by
  have e : vecTensor (Pi.single i (1 : ℂ)) (Pi.single j 1) = Pi.single (i, j) 1 := by
    funext ⟨a, b⟩
    simp only [vecTensor, Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [show B.mul (Pi.single i 1) (Pi.single j 1) = B.m *ᵥ Pi.single (i, j) 1 by rw [← e]; rfl]
  have e2 : B.m *ᵥ Pi.single (i, j) 1 = fun k => B.m k (i, j) := by
    funext k
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e2]
  simp only [τ, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [_root_.star_star, mul_comm]

/-- The trace of the product of basis vectors is the conjugate of the star coordinate. -/
theorem τ_mul_single (i j : Fin B.N) :
    B.τ (B.mul (Pi.single i 1) (Pi.single j 1)) = star (B.sstar (Pi.single i 1) j) := by
  have h := B.τ_form (B.sstar (Pi.single i 1)) (Pi.single j 1)
  rw [B.sstar_sstar] at h
  rw [h]
  simp [inner, dotProduct, Pi.single_apply]

/-- The squared norm of the coproduct of the unit vector is the dimension `N`. -/
theorem inner_mH_u : inner (B.mᴴ *ᵥ B.u) (B.mᴴ *ᵥ B.u) = (B.N : ℂ) := by
  have hi : ∀ i, ∑ j, star (B.sstar (Pi.single i 1) j) * B.sstar (Pi.single i 1) j = 1 := fun i => by
    have := B.inner_sstar (Pi.single i (1 : ℂ)) (Pi.single i 1)
    simp only [inner, dotProduct, Pi.star_apply] at this
    rw [this]
    simp [Pi.single_apply]
  rw [inner, dotProduct, Fintype.sum_prod_type]
  simp only [Pi.star_apply, mH_u_apply, τ_mul_single, _root_.star_star]
  rw [Finset.sum_congr rfl fun i _ => hi i]
  simp

/-- **Standard loops of a graded-simple block**: `m mᴴ = τ(1)`. -/
theorem m_mul_conjTranspose_m (hB : B.GradedSimple) (hstd : B.Standard) : B.m * B.mᴴ = B.τ B.u • 1 := by
  obtain ⟨c, hc⟩ := exists_gram_eq_smul hB
  by_cases hN : B.N = 0
  · ext i
    exact absurd i.isLt (by omega)
  have h1 : inner B.u (B.m *ᵥ (B.mᴴ *ᵥ B.u)) = inner (B.mᴴ *ᵥ B.u) (B.mᴴ *ᵥ B.u) := by
    simp only [inner, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rw [mulVec_mulVec, hc, _root_.Matrix.smul_mulVec, one_mulVec, inner_mH_u] at h1
  have hτ : B.τ B.u ≠ 0 := by
    intro h
    have := hstd
    rw [FinSuperStarAlgebra.Standard, h] at this
    norm_num at this
    exact hN (by exact_mod_cast this.symm)
  have h2 : c * B.τ B.u = B.τ B.u * B.τ B.u := by
    have e : inner B.u (c • B.u) = c * B.τ B.u := by simp [inner, τ, dotProduct_smul]
    rw [← e, h1, ← pow_two, hstd]
  rw [hc, mul_right_cancel₀ hτ h2]

/-! ### Transport along a unitary of coordinates -/

section Transport

variable (B) {n : ℕ} (V : Matrix (Fin n) (Fin B.N) ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)

/-- Transporting the product along an isometry `V` is the product of the transported vectors. -/
theorem transport_mul (x y : Fin n → ℂ) :
    (V * B.m * (Vᴴ ⊗ₖ Vᴴ)) *ᵥ vecTensor x y = V *ᵥ B.mul (Vᴴ *ᵥ x) (Vᴴ *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_vecTensor]
  rfl

/-- The conjugate of `Vᴴ x` is `Vᵀ` applied to the conjugate of `x`. -/
theorem star_conjTranspose_mulVec (x : Fin n → ℂ) : star (Vᴴ *ᵥ x) = Vᵀ *ᵥ star x := by
  funext i
  simp only [Pi.star_apply, mulVec, dotProduct, conjTranspose_apply, transpose_apply, star_sum, star_mul',
    _root_.star_star]

/-- Transporting the star along `V` is the star of the transported vector. -/
theorem transport_star (x : Fin n → ℂ) :
    (V * B.st * Vᵀ) *ᵥ star x = V *ᵥ B.sstar (Vᴴ *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← star_conjTranspose_mulVec]
  rfl

/-- Transporting `γ` along `V` is `γ` on the transported vector. -/
theorem transport_γ (x : Fin n → ℂ) : (V * B.γ * Vᴴ) *ᵥ x = V *ᵥ (B.γ *ᵥ (Vᴴ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]

include h1 in
/-- `Vᴴ` undoes `V`. -/
theorem conjTranspose_mulVec_mulVec (y : Fin B.N → ℂ) : Vᴴ *ᵥ (V *ᵥ y) = y := by
  rw [mulVec_mulVec, h1, one_mulVec]

include h2 in
/-- `V` undoes `Vᴴ` on vectors. -/
theorem mulVec_conjTranspose_mulVec (x : Fin n → ℂ) : V *ᵥ (Vᴴ *ᵥ x) = x := by
  rw [mulVec_mulVec, h2, one_mulVec]

/-- **The transport of a finite `*`-superalgebra along a unitary of coordinates.** -/
def transport : FinSuperStarAlgebra where
  N := n
  γ := V * B.γ * Vᴴ
  m := V * B.m * (Vᴴ ⊗ₖ Vᴴ)
  u := V *ᵥ B.u
  st := V * B.st * Vᵀ
  γ_invol := by
    rw [show V * B.γ * Vᴴ * (V * B.γ * Vᴴ) = V * B.γ * (Vᴴ * V) * B.γ * Vᴴ by simp only [Matrix.mul_assoc],
      h1, Matrix.mul_one, Matrix.mul_assoc V, B.γ_invol, Matrix.mul_one, h2]
  γ_herm := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, B.γ_herm, Matrix.mul_assoc]
  assoc x y z := by
    simp only [transport_mul, conjTranspose_mulVec_mulVec B V h1]
    rw [B.mul_assoc']
  unit_left x := by
    rw [transport_mul, conjTranspose_mulVec_mulVec B V h1]
    rw [B.one_mul', mulVec_conjTranspose_mulVec B V h2]
  unit_right x := by
    rw [transport_mul, conjTranspose_mulVec_mulVec B V h1]
    rw [B.mul_one', mulVec_conjTranspose_mulVec B V h2]
  even x y := by
    simp only [transport_γ, transport_mul, conjTranspose_mulVec_mulVec B V h1]
    rw [B.γ_mul]
  star_mul x y := by
    simp only [transport_star, transport_mul, conjTranspose_mulVec_mulVec B V h1]
    rw [B.sstar_mul]
  star_star x := by
    simp only [transport_star, conjTranspose_mulVec_mulVec B V h1, B.sstar_sstar]
    exact mulVec_conjTranspose_mulVec B V h2 x
  star_even x := by
    simp only [transport_star, transport_γ, conjTranspose_mulVec_mulVec B V h1]
    rw [B.γ_sstar]
  trace x y := by
    simp only [transport_mul]
    have e : ∀ w, star (V *ᵥ B.u) ⬝ᵥ (V *ᵥ w) = B.τ w := fun w => inner_unitary V h1 B.u w
    rw [e, e]
    exact B.τ_mul_comm _ _
  form x y := by
    simp only [transport_star, transport_mul, conjTranspose_mulVec_mulVec B V h1]
    have e : ∀ w, star (V *ᵥ B.u) ⬝ᵥ (V *ᵥ w) = B.τ w := fun w => inner_unitary V h1 B.u w
    rw [e, B.τ_form]
    have := inner_unitary V h1 (Vᴴ *ᵥ x) (Vᴴ *ᵥ y)
    rw [mulVec_conjTranspose_mulVec B V h2, mulVec_conjTranspose_mulVec B V h2] at this
    exact this.symm

/-- **Graded simplicity is carried along a unitary of coordinates.** -/
theorem transport_gradedSimple (hB : B.GradedSimple) : (B.transport V h1 h2).GradedSimple := by
  rw [gradedSimple_iff_supercentreScalar]
  intro t he ho
  have hm : ∀ a b, (B.transport V h1 h2).mul a b = V *ᵥ B.mul (Vᴴ *ᵥ a) (Vᴴ *ᵥ b) :=
    fun a b => transport_mul B V a b
  have hg : ∀ a, (B.transport V h1 h2).γ *ᵥ a = V *ᵥ (B.γ *ᵥ (Vᴴ *ᵥ a)) := fun a => transport_γ B V a
  obtain ⟨c, hc⟩ := eq_smul_unit_of_supercentral hB (t := Vᴴ *ᵥ t)
    (fun y hy => by
      have := he (V *ᵥ y) (by refine (hg _).trans ?_; erw [conjTranspose_mulVec_mulVec B V h1, hy]; rfl)
      erw [hm, hm, conjTranspose_mulVec_mulVec B V h1] at this
      have := congrArg (Vᴴ *ᵥ ·) this
      simpa only [conjTranspose_mulVec_mulVec B V h1] using this)
    (fun y hy => by
      have := ho (V *ᵥ y) (by
        refine (hg _).trans ?_; erw [conjTranspose_mulVec_mulVec B V h1, hy, mulVec_neg]; rfl)
      erw [hm, hm, hg, conjTranspose_mulVec_mulVec B V h1, conjTranspose_mulVec_mulVec B V h1] at this
      have := congrArg (Vᴴ *ᵥ ·) this
      simpa only [conjTranspose_mulVec_mulVec B V h1] using this)
  refine ⟨c, ?_⟩
  rw [← mulVec_conjTranspose_mulVec B V h2 t, hc, mulVec_smul]
  rfl

end Transport

/-- **The loop of a block**: `τ(1) = Σ_i |u_i|²`. -/
def loopValue (B : FinSuperStarAlgebra) : ℝ := ∑ i, ‖B.u i‖ ^ 2

/-- The trace of the unit is the loop value. -/
theorem τ_u_eq_loopValue : B.τ B.u = (B.loopValue : ℂ) := τ_u_eq

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar
open _root_.Matrix
open scoped Kronecker

universe u v

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- **A chart of the fibre of an algebra object onto a block**: a unitary of coordinates carrying the product, the
unit and the parity of the finite `*`-superalgebra `B` to the reading of `(m, u)` in the fibre. -/
structure LetterBlockChart {X : C} (m : X ⊗ X ⟶ X) (u : 𝟙_ C ⟶ X) (B : FinSuperStarAlgebra) where
  U : Matrix (Fin (ω.n X)) (Fin B.N) ℂ
  unitary_left : U * Uᴴ = 1
  unitary_right : Uᴴ * U = 1
  read_mul : ω.map m * ω.J X X = U * B.m * (Uᴴ ⊗ₖ Uᴴ)
  read_unit : ∀ k j, ω.map u k j = (U *ᵥ B.u) k
  read_parity : ω.γ X * U = U * B.γ

namespace LetterBlockChart

variable {ω} {X : C} {m : X ⊗ X ⟶ X} {u : 𝟙_ C ⟶ X} {B : FinSuperStarAlgebra}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fibre dimension is the dimension of the block. -/
theorem n_eq (F : LetterBlockChart ω m u B) : ω.n X = B.N := by
  have h := card_eq_of_unitary F.U F.unitary_right F.unitary_left
  simpa using h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **Standard loops from a chart onto a graded-simple block with standard trace**: `m^† ≫ m = τ(1)` and
`u ≫ u^† = τ(1)`. -/
theorem loops (F : LetterBlockChart ω m u B) (hB : B.GradedSimple) (hstd : B.Standard) :
    d.adjoint m ≫ m = (B.loopValue : ℂ) • 𝟙 X ∧ u ≫ d.adjoint u = (B.loopValue : ℂ) • 𝟙 (𝟙_ C) :=
  ⟨fibre_loop_of_reading ω m F.U F.unitary_left F.unitary_right B.m F.read_mul _
      (by rw [FinSuperStarAlgebra.m_mul_conjTranspose_m hB hstd, FinSuperStarAlgebra.τ_u_eq_loopValue]),
    fibre_unitNorm_of_reading ω u F.U F.unitary_right B.u F.read_unit _ FinSuperStarAlgebra.τ_u_eq_loopValue⟩

/-- **Separability from a chart onto a graded-simple block.** -/
theorem sep (F : LetterBlockChart ω m u B) (hB : B.GradedSimple) :
    ∃ c : ℂ, sepMor d m u = c • (d.adjoint u ≫ u) := by
  refine (ω.gradedSimple_iff_sepMor m u (B.transport F.U F.unitary_right F.unitary_left) rfl ?_ ?_ ?_).mp
    (FinSuperStarAlgebra.transport_gradedSimple B F.U F.unitary_right F.unitary_left hB)
  · intro k i j
    exact (congrFun (congrFun F.read_mul _) _).symm
  · intro k
    exact (F.read_unit _ ω.unitIdx).symm
  · intro k l
    have e : ω.γ X = F.U * B.γ * F.Uᴴ := by
      rw [← F.read_parity, Matrix.mul_assoc, F.unitary_left, Matrix.mul_one]
    exact (congrFun (congrFun e _) _).symm

end LetterBlockChart

end Abstract

section Letters

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

end VWord

end Letters

end SymPlGH.Evaluation.Odd.Record
