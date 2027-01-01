module

public import SymPlGH.Hardness.Ordinary.Chart.ChartBlock
public import SymPlGH.Hardness.Ordinary.Chart.FactorChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The factor form from the saturated chart

Theorem 34.5 with Lemmas 32.3 and 35.4.
`factorForm_of_setting` assembles `FactorForm P L X` from a `ChartSetting`
of the core of the lift, the endpoint data of the pump on its support
components (constant positive diagonal, Ising slopes in `(0, 1)`), the
Kronecker form of Lemma 35.4 on the components and the algebraicity of the core
and of the slopes: the factors `γ, A, B, U` are those of
`FactorAlgebra` on the label, the block form of the pump is `block_form`,
the grading is `graded`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix

/-- The product of two algebraic numbers is algebraic. -/
theorem isAlgebraic_mul' {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x * y) := by
  rw [isAlgebraic_iff_isIntegral] at hx hy ⊢
  exact hx.mul hy

/-- The conjugate of an algebraic number is algebraic. -/
theorem isAlgebraic_star' {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (star x) :=
  hx.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The factor form** from the saturated chart in its label. -/
theorem factorForm_of_setting {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (C : ChartSetting L.order) (hH : C.H = L.core) (he : 1 ≤ C.e) (hh : 2 ≤ C.h)
    (Sz : Set ℝ) (hSz : Sz.Infinite) (hSz1 : ∀ z ∈ Sz, 0 < z ∧ z < 1) (hK : C.KroneckerForm Sz)
    (c : ℝ) (hc : 0 < c) (ρ : Fin L.order → Fin C.e → ℝ) (ρ_pos : ∀ u l, 0 < ρ u l)
    (ρ_lt : ∀ u l, ρ u l < 1) (ρ_alg : ∀ u l, IsAlgebraic ℚ (ρ u l))
    (ρ_const : ∀ u v, C.F u v → ρ u = ρ v)
    (form : ∀ u v, C.F u v → X u v = c * isingEntry (ρ u) (C.φ u) (C.φ v))
    (twin : ∀ u v, X u = X v ↔ C.E u v) (supp : ∀ u v, X u v ≠ 0 ↔ C.F u v)
    (diam : ∀ w w', realDiam L.core X w = realDiam L.core X w' ↔ C.G w w')
    (core_alg : ∀ u v, IsAlgebraic ℚ (L.core u v)) :
    Nonempty (FactorForm P L X) := by
  obtain ⟨ρ', hρ', hblock⟩ := C.block_form (C.hamming_psi he Sz hSz hSz1 hK) X c ρ ρ_const form
  have hS : 0 < Fintype.card (Fin C.s) := by simpa using C.s_pos
  have hA : 0 < Fintype.card (Fin C.h) := by simpa using C.h_pos
  have hM := C.card_cube
  let g := C.grid
  let p₀ := C.p₀
  let a₀ := C.a₀
  let x₀ : Cube C.e := 0
  have Hg_alg : ∀ u v, IsAlgebraic ℚ (C.Hg u v) := fun u v => by
    simp only [ChartSetting.Hg, hH]; exact core_alg _ _
  refine ⟨{
    h := C.h, s := C.s, e := C.e
    two_le_h := hh, one_le_e := he, s_pos := C.s_pos, order_eq := C.hn
    label := C.label
    twin_iff := fun u v => (twin u v).trans (C.relE u v)
    supp_iff := fun u v => (supp u v).trans (C.relF u v)
    diam_twin := fun w w' => (diam w w').trans (C.relG w w')
    ρ' := ρ'
    ρ'_pos := fun i p l => by obtain ⟨u, l', h⟩ := hρ' i p l; rw [h]; exact ρ_pos u l'
    ρ'_lt_one := fun i p l => by obtain ⟨u, l', h⟩ := hρ' i p l; rw [h]; exact ρ_lt u l'
    ρ'_algebraic := fun i p l => by obtain ⟨u, l', h⟩ := hρ' i p l; rw [h]; exact ρ_alg u l'
    scale := c, scale_pos := hc
    block_form := fun u v h1 h2 => hblock u v ((C.relF u v).mpr ⟨h1, h2⟩)
    γ := fun i j X => FactorAlgebra.γ C.Hg p₀ x₀ a₀ i j X.1 X.2
    A := fun i j => Matrix.of (FactorAlgebra.V C.Hg p₀ x₀ a₀ i j)
    B := fun i j => Matrix.of (FactorAlgebra.Gm C.Hg p₀ a₀ i j)
    U := fun i X => Matrix.of fun a j => FactorAlgebra.U C.Hg p₀ x₀ a₀ i X.1 X.2 j a
    γ_unit := fun i j X => FactorAlgebra.γ_unit g p₀ x₀ a₀ i j X.1 X.2
    A_unit := fun i j p r => FactorAlgebra.V_unit g p₀ x₀ a₀ i j p r
    B_unit := fun i j x y => FactorAlgebra.gm_unit g p₀ a₀ i j x y
    U_unit := fun i X a j => FactorAlgebra.U_unit g p₀ x₀ a₀ i X.1 X.2 j a
    A_hadamard := fun i j => by
      ext p r
      have := FactorAlgebra.V_rows g p₀ x₀ a₀ hS hM hA (Equiv.refl _) i j p r
      simp only [Fintype.card_fin] at this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply]
      exact this
    B_hadamard := fun i j => by
      ext x y
      have := FactorAlgebra.Gm_rows g p₀ x₀ a₀ hS hM hA (Equiv.refl _) i j x y
      simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply]
      exact_mod_cast this
    U_hadamard := fun i X => by
      ext a a'
      have := FactorAlgebra.u_rows g p₀ x₀ a₀ hS hM hA i X.1 X.2 a a'
      simp only [Fintype.card_fin] at this
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.of_apply]
      exact this
    U_row := fun i X j => FactorAlgebra.u_base g p₀ x₀ a₀ i X.1 X.2 j
    A_transpose := fun i j => by
      ext p r
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact FactorAlgebra.V_symm g p₀ x₀ a₀ i j r p
    B_transpose := fun i j => by
      ext x y
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact FactorAlgebra.gm_symm g p₀ a₀ i j y x
    factor := fun u v => by
      have := FactorAlgebra.factor_form g p₀ x₀ a₀ (C.label u).1 (C.label u).2.1 (C.label u).2.2.1
        (C.label u).2.2.2 (C.label v).1 (C.label v).2.1 (C.label v).2.2.1 (C.label v).2.2.2
      simp only [ChartSetting.Hg, Prod.mk.eta, Equiv.symm_apply_apply, hH] at this
      simpa only [Matrix.of_apply] using this
    B_graded := fun i j => by
      simpa only [IsGraded, Matrix.of_apply] using C.graded he Sz hSz hSz1 hK i j
    algebraic := by
      have hC : ∀ i k p x r y, IsAlgebraic ℚ (FactorAlgebra.C C.Hg a₀ i k p x r y) :=
        fun _ _ _ _ _ _ => Hg_alg _ _
      refine ⟨fun i j X => ?_, fun i j p r => ?_, fun i j x y => ?_, fun i X a j => ?_⟩
      · exact isAlgebraic_mul' (hC _ _ _ _ _ _) (isAlgebraic_star' (hC _ _ _ _ _ _))
      · simp only [Matrix.of_apply, FactorAlgebra.V]
        exact isAlgebraic_mul' (isAlgebraic_mul' (isAlgebraic_mul' (hC _ _ _ _ _ _)
          (isAlgebraic_star' (hC _ _ _ _ _ _))) (isAlgebraic_star' (hC _ _ _ _ _ _))) (hC _ _ _ _ _ _)
      · exact hC _ _ _ _ _ _
      · simp only [Matrix.of_apply, FactorAlgebra.U]
        exact isAlgebraic_mul' (Hg_alg _ _) (isAlgebraic_star' (Hg_alg _ _)) }⟩

end SymPlGH.Hardness.Ordinary.Chart
