module

public import SymPlGH.Hardness.Ordinary.Chart.ChartSetting
public import SymPlGH.Hardness.Ordinary.Chart.CubeMetric

/-!
# The coherent metric of the saturated chart

See Lemma 35.4. With the label of `ChartSetting`, put
`Q_i(z)(x, x') := Δ(R(z))(u_x, u_{x'}) / (q 2^e)` at the colours
`u_x = (i, base i, x, 0)` of the base support component of `i`. Then `Q_i`
is a polynomial family with diagonal `((1 + z)/2)^e`, unit row sums
(`Δ(R(z))` vanishes between outer labels by `diamond_grid` and is read on the
`D(F)`-classes), `Q_i(0) = 2^{−e} J` (from `Δ(P_E) = q 1_O`) and
`Q_i(1) = I` (from `Δ(P_F) = q 1_G`). Every component `(i, p)` reads `Q_i` in
its own chart `ψ_{i,p}`; under the Kronecker form on the components
(`KroneckerForm`, Lemma 31.7 (i) on the restricted component palette),
`isotropic_of_kronecker` applies in every chart, and all charts of one
outer label induce the Hamming metric of the label (`hamming_psi`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix Polynomial

namespace ChartSetting

variable {n : ℕ} (C : ChartSetting n)

/-- **The Kronecker form on the support components** (Lemma 35.4, by Lemma 31.7
on the restricted component palette): at every `z` of an infinite set of
algebraic numbers in `(0, 1)`, on every support component the diamond of
`R(z)` is a product in the chart `φ`. -/
def KroneckerForm (Sz : Set ℝ) : Prop :=
  ∀ z ∈ Sz, ∀ u₀ : Fin n, ∃ (c : ℝ) (t : Fin C.e → ℝ), ∀ u v, C.F u₀ u → C.F u₀ v →
    realOppositeDiamond C.H (C.R z) u v = c * isingEntry t (C.φ u) (C.φ v)

/-- A nonzero entry of the matrix `R(z)` lies in the support relation. -/
theorem r_supp (z : ℝ) (a b : Fin n) (hab : C.R z a b ≠ 0) : C.F a b := by
  by_contra hF
  apply hab
  have hF' : ¬ C.cube.F a b := hF
  simp only [R, CubeChart.isoKernel, hF', ↓reduceIte]

/-- The diamond of `R(z)` is read on the `D(F)`-classes. -/
theorem diam_twins (z : ℝ) {u u' v v' : Fin n} (hu : C.G u u') (hv : C.G v v') :
    realOppositeDiamond C.H (C.R z) u v = realOppositeDiamond C.H (C.R z) u' v' := by
  have rows := fun {a b : Fin n} (h : C.G a b) =>
    diamond_row_eq_of_dual C.H C.hd C.F (C.R z) (C.r_supp z) (C.dualG h)
  rw [rows hu, C.realOppositeDiamond_symm' _ v, rows hv, C.realOppositeDiamond_symm' _ u']

/-- The family `Q_i`. -/
def Q (i : Fin C.h) (z : ℝ) (x y : Cube C.e) : ℝ :=
  realOppositeDiamond C.H (C.R z) (C.label.symm (i, C.base i, x, C.a₀))
    (C.label.symm (i, C.base i, y, C.a₀)) / (n * 2 ^ C.e)

include C in
/-- The order of the chart is positive. -/
theorem n_pos : (0 : ℝ) < n := by
  have := C.h_pos; have := C.s_pos
  rw [C.hn]; push_cast; positivity

/-- The diagonal entries of `Q_i(z)` equal `((1 + z) / 2) ^ e`. -/
theorem q_diag (i z x) : C.Q i z x x = ((1 + z) / 2) ^ C.e := by
  unfold Q
  rw [realOppositeDiamond_diagonal _ _ C.hd]
  have : ∀ a, ∑ b, C.R z a b = (1 + z) ^ C.e := fun a => C.cube.isoKernel_rowSum z a
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := n_pos C
  rw [div_pow]
  field_simp

/-- Every entry of `Q_i(z)` is a real polynomial in `z`. -/
theorem q_poly (i x y) : ∃ q : ℝ[X], ∀ z, C.Q i z x y = q.eval z := by
  obtain ⟨P, hP⟩ := diamond_isoKernel_poly C.cube C.H (C.label.symm (i, C.base i, x, C.a₀))
    (C.label.symm (i, C.base i, y, C.a₀))
  refine ⟨Polynomial.C ((n * 2 ^ C.e : ℝ)⁻¹) * P, fun z => ?_⟩
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← hP z]
  unfold R
  ring

/-- Two colours are twins exactly when they lie in the same support component with the same cube
    coordinate. -/
theorem hE_cube (u v : Fin n) : C.E u v ↔ C.cube.F u v ∧ C.cube.φ u = C.cube.φ v := by
  constructor
  · intro hE
    have hF : C.F u v := by
      have := (C.relE u v).mp hE; exact (C.relF u v).mpr ⟨this.1, this.2.1⟩
    exact ⟨hF, (C.twin u v hF).mp hE⟩
  · rintro ⟨hF, hφ⟩
    exact (C.twin u v hF).mpr hφ

/-- Every entry of `Q_i(0)` equals `2 ^ (-e)`. -/
theorem Q_zero (i x y) : C.Q i 0 x y = ((2 : ℝ) ^ C.e)⁻¹ := by
  unfold Q R
  rw [C.cube.isoKernel_zero C.E C.hE_cube C.wE, C.diamE]
  have hO : C.O (C.label.symm (i, C.base i, x, C.a₀)) (C.label.symm (i, C.base i, y, C.a₀)) :=
    (C.relO _ _).mpr (by simp)
  have := n_pos C
  simp only [hO, ↓reduceIte]
  field_simp

/-- `Q_i(1)` is the identity matrix. -/
theorem q_one (i x y) : C.Q i 1 x y = if x = y then 1 else 0 := by
  unfold Q R
  rw [C.cube.isoKernel_one C.wF, realOppositeDiamond_smul, Matrix.smul_apply,
    show matrixClassAverage C.cube.F = matrixClassAverage C.F from rfl, C.diamF]
  have hG : C.G (C.label.symm (i, C.base i, x, C.a₀)) (C.label.symm (i, C.base i, y, C.a₀)) ↔
      x = y := by
    rw [C.relG]; simp
  have := n_pos C
  by_cases hxy : x = y
  · subst hxy
    have hGu : C.G (C.label.symm (i, C.base i, x, C.a₀)) (C.label.symm (i, C.base i, x, C.a₀)) :=
      C.G.refl _
    simp only [hGu, ↓reduceIte, smul_eq_mul]
    field_simp
  · simp only [mt hG.mp hxy, ↓reduceIte, hxy, smul_eq_mul, mul_zero, zero_div]

/-- The base residue label `0`. -/
def p₀ : Fin C.s := ⟨0, C.s_pos⟩

/-- The cube has at least one point. -/
theorem card_cube : 0 < Fintype.card (Cube C.e) := Fintype.card_pos

/-- The diamond of `R(z)` vanishes between outer labels. -/
theorem diam_off (z : ℝ) {i i' : Fin C.h} (hii : i ≠ i') (p x a p' x' a') :
    realOppositeDiamond C.H (C.R z) (C.label.symm (i, p, x, a)) (C.label.symm (i', p', x', a')) =
      0 := by
  rw [realDiamond_label]
  simp only [C.r_label z]
  rw [FactorAlgebra.diamond_grid C.grid C.p₀ 0 C.a₀ (by simpa using C.s_pos) C.card_cube
    (by simpa using C.h_pos) (Equiv.refl _) _ i p x a i' p' x' a']
  simp [hii]

/-- **The row sums of `Q_i` are one.** -/
theorem q_rows (i z x) : ∑ y, C.Q i z x y = 1 := by
  set u := C.label.symm (i, C.base i, x, C.a₀)
  have total := realOppositeDiamond_rowSum C.H (C.R z) C.hd u
  rw [show Matrix.trace (C.R z) = Fintype.card (Fin n) * (C.h : ℝ)⁻¹ from
    C.cube.isoKernel_trace z] at total
  rw [← Equiv.sum_comp C.label.symm] at total
  simp only [Fintype.sum_prod_type] at total
  rw [Finset.sum_eq_single i] at total
  · have hterm : ∀ p' x' a', realOppositeDiamond C.H (C.R z) u (C.label.symm (i, p', x', a')) =
        realOppositeDiamond C.H (C.R z) u (C.label.symm (i, C.base i, x', C.a₀)) := by
      intro p' x' a'
      exact C.diam_twins z (C.G.refl u) ((C.relG _ _).mpr (by simp))
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
    rw [← Finset.mul_sum] at total
    unfold Q
    rw [← Finset.sum_div]
    have hn := C.hn
    have hh : (C.h : ℝ) ≠ 0 := by exact_mod_cast C.h_pos.ne'
    have hs : (C.s : ℝ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have hsum : ∑ y, realOppositeDiamond C.H (C.R z) u (C.label.symm (i, C.base i, y, C.a₀)) =
        n * 2 ^ C.e := by
      have h1 := total
      have hnr : (n : ℝ) = C.h * C.h * C.s * 2 ^ C.e := by
        have : (n : ℝ) = ((C.h * C.h * C.s * 2 ^ C.e : ℕ) : ℝ) := by exact_mod_cast hn
        rw [this]; push_cast; ring
      rw [hnr] at h1 ⊢
      field_simp at h1
      have hpos : (0 : ℝ) < C.h * C.h * C.s := by positivity
      nlinarith [h1]
    rw [hsum]
    have := n_pos C
    field_simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ =>
      Finset.sum_eq_zero fun a' _ => ?_
    exact C.diam_off z (Ne.symm hi') _ _ _ _ _ _
  · simp

/-- Under the Kronecker form, each `Q_i(z)` is a scalar times an Ising matrix in the cube
    coordinates of a support component. -/
theorem q_kron (Sz : Set ℝ) (hK : C.KroneckerForm Sz) (i p) :
    ∀ z ∈ Sz, ∃ (c : ℝ) (t : Fin C.e → ℝ), ∀ x y,
      C.Q i z x y = c * isingEntry t (C.psi i p x) (C.psi i p y) := by
  intro z hz
  obtain ⟨c, t, hct⟩ := hK z hz (C.label.symm (i, p, 0, C.a₀))
  refine ⟨c / (n * 2 ^ C.e), t, fun x y => ?_⟩
  unfold Q
  rw [C.diam_twins z (u' := C.label.symm (i, p, x, C.a₀)) (v' := C.label.symm (i, p, y, C.a₀))
    ((C.relG _ _).mpr (by simp)) ((C.relG _ _).mpr (by simp))]
  rw [hct _ _ ((C.relF _ _).mpr (by simp)) ((C.relF _ _).mpr (by simp))]
  simp only [psi]
  ring

/-- The chart of a component as a permutation of the cube labels. -/
def psiEquiv (i : Fin C.h) (p : Fin C.s) : Cube C.e ≃ Cube C.e :=
  Equiv.ofBijective (C.psi i p) (Finite.injective_iff_bijective.mp (C.psi_injective i p))

/-- **The coherent metric** (Lemma 35.4): every component chart of an outer label
induces the Hamming metric of the label. -/
theorem hamming_psi (he : 1 ≤ C.e) (Sz : Set ℝ) (hSz : Sz.Infinite)
    (hSz1 : ∀ z ∈ Sz, 0 < z ∧ z < 1) (hK : C.KroneckerForm Sz) (i p x y) :
    hamming (C.psi i p x + C.psi i p y) = hamming (x + y) := by
  have iso := fun q => isotropic_of_kronecker he (C.Q i) (C.psiEquiv i q) Sz hSz hSz1 (C.q_poly i)
    (C.q_diag i) (fun z _ x => C.q_rows i z x) (C.Q_zero i) (C.q_one i) (C.q_kron Sz hK i q)
  have := hamming_eq_of_isotropic (C.Q i) _ _ (iso p) (iso (C.base i)) x y
  simpa only [psiEquiv, Equiv.ofBijective_apply, C.psi_base] using this

end ChartSetting

end SymPlGH.Hardness.Ordinary.Chart
