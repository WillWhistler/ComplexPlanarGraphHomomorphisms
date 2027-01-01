module

public import SymPlGH.Hardness.Ordinary.Chart.ChartCoherent
public import SymPlGH.Hardness.Ordinary.Chart.Grading
public import SymPlGH.Hardness.Ordinary.Chart.HammingIso

/-!
# The pump and the grading in the coherent label

Theorem 34.5 and Lemma 35.4. Once every component chart of an outer label induces the
Hamming metric of the label (`ChartSetting.hamming_psi`):

* `block_form`: on every support component the pump is an Ising product in
  the cube coordinate of the label, with the slopes of the component permuted
  (`hamming_isometry`);
* `graded`: every active factor `G_ik` of the factor form is graded
  Lemma 35.4: the diamond of `R(z)` at two colours of one outer label is, by
  `diamond_grid`, `h s Σ_k ⟨w_k, W(z)^{⊗e} w_k⟩` with
  `w_k(y) = G_ki(y, x) conj G_ki(y, x')`, and by Lemma 35.4 it is
  `q λ_{|x + x'|}(z)`, so `wcoef_eq_zero_of_quadratic` applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix

namespace ChartSetting

variable {n : ℕ} (C : ChartSetting n)

/-- **The pump in the coherent label.** -/
theorem block_form (hcoh : ∀ i p x y, hamming (C.psi i p x + C.psi i p y) = hamming (x + y))
    (X : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (ρ : Fin n → Fin C.e → ℝ)
    (ρ_const : ∀ u v, C.F u v → ρ u = ρ v)
    (form : ∀ u v, C.F u v → X u v = c * isingEntry (ρ u) (C.φ u) (C.φ v)) :
    ∃ ρ' : Fin C.h → Fin C.s → Fin C.e → ℝ,
      (∀ i p l, ∃ u l', ρ' i p l = ρ u l') ∧
      ∀ u v, C.F u v → X u v =
        c * isingEntry (ρ' (C.label u).1 (C.label u).2.1) (C.label u).2.2.1 (C.label v).2.2.1 := by
  have iso := fun i p => hamming_isometry (C.psi i p) (hcoh i p)
  choose σ b hσ using iso
  let ρ' : Fin C.h → Fin C.s → Fin C.e → ℝ := fun i p l =>
    ρ (C.label.symm (i, p, 0, C.a₀)) ((σ i p).symm l)
  refine ⟨ρ', fun i p l => ⟨_, _, rfl⟩, fun u v huv => ?_⟩
  have hl := (C.relF u v).mp huv
  have hu : C.φ u = C.psi (C.label u).1 (C.label u).2.1 (C.label u).2.2.1 := by
    have := C.φ_label (C.label u).1 (C.label u).2.1 (C.label u).2.2.1 (C.label u).2.2.2
    simpa using this
  have hv : C.φ v = C.psi (C.label u).1 (C.label u).2.1 (C.label v).2.2.1 := by
    have := C.φ_label (C.label v).1 (C.label v).2.1 (C.label v).2.2.1 (C.label v).2.2.2
    rw [← hl.1, ← hl.2] at this
    simpa [hl.1, hl.2] using this
  have hρ : ρ u = ρ (C.label.symm ((C.label u).1, (C.label u).2.1, 0, C.a₀)) :=
    ρ_const _ _ ((C.relF _ _).mpr (by simp))
  rw [form u v huv, hu, hv, hρ]
  congr 1
  set i := (C.label u).1
  set p := (C.label u).2.1
  set x := (C.label u).2.2.1
  set y := (C.label v).2.2.1
  set ρ₀ := ρ (C.label.symm (i, p, 0, C.a₀))
  unfold isingEntry
  have hpt : ∀ l, (if C.psi i p x l = C.psi i p y l then (1 : ℝ) else ρ₀ l) =
      (fun c' => if x c' = y c' then (1 : ℝ) else ρ₀ ((σ i p).symm c')) (σ i p l) := by
    intro l
    simp only [hσ i p, add_left_inj, Equiv.symm_apply_apply]
  rw [Finset.prod_congr rfl fun l _ => hpt l]
  exact Equiv.prod_comp (σ i p) (fun c' => if x c' = y c' then (1 : ℝ) else ρ₀ ((σ i p).symm c'))

/-- The quadratic forms of the isotropic kernel are real at real `z`. -/
theorem quad_real {e : ℕ} (w : Cube e → ℂ) (z : ℝ) :
    ∃ r : ℝ, ∑ y, ∑ y', (z : ℂ) ^ hamming (y + y') * (w y * star (w y')) = r := by
  refine ⟨((2 : ℝ) ^ e)⁻¹ * ∑ v, ((1 + z) ^ (e - hamming v) * (1 - z) ^ hamming v) *
    Complex.normSq (wcoef w v), ?_⟩
  rw [quad_walsh]
  push_cast
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.star_def, Complex.mul_conj]
  simp [lam]

/-- **The active factors are graded** (Lemma 35.4). -/
theorem graded (he : 1 ≤ C.e) (Sz : Set ℝ) (hSz : Sz.Infinite) (hSz1 : ∀ z ∈ Sz, 0 < z ∧ z < 1)
    (hK : C.KroneckerForm Sz) (i k : Fin C.h) : IsGraded (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ i k) := by
  intro x x'
  have hcoh := C.hamming_psi he Sz hSz hSz1 hK
  set d := hamming (x + x')
  have hd : d ≤ C.e := hamming_le _
  let w : Fin C.h → Cube C.e → ℂ := fun k' y =>
    FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y x * star (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y x')
  have hQ := isotropic_of_kronecker he (C.Q i) (C.psiEquiv i (C.base i)) Sz hSz hSz1 (C.q_poly i)
    (C.q_diag i) (fun z _ x => C.q_rows i z x) (C.Q_zero i) (C.q_one i)
    (C.q_kron Sz hK i (C.base i))
  simp only [psiEquiv, Equiv.ofBijective_apply, C.psi_base] at hQ
  have key : ∀ z : ℝ, ∑ k', ∑ y, ∑ y', (z : ℂ) ^ hamming (y + y') * (w k' y * star (w k' y')) =
      ((n : ℂ) / (C.h * C.s)) * lam C.e d z := by
    intro z
    -- the diamond at two colours of the base component
    have hdiam := realDiamond_label C (C.R z) (i, C.base i, x, C.a₀) (i, C.base i, x', C.a₀)
    simp only [C.r_label z] at hdiam
    rw [FactorAlgebra.diamond_grid C.grid C.p₀ 0 C.a₀ (by simpa using C.s_pos) C.card_cube
      (by simpa using C.h_pos) (Equiv.refl _) _ i _ x C.a₀ i _ x' C.a₀] at hdiam
    simp only [↓reduceIte, hcoh] at hdiam
    have hsum : ∑ k' : Fin C.h, ∑ _r : Fin C.s, ∑ y : Cube C.e, ∑ y' : Cube C.e, ((C.h : ℂ))⁻¹ * (z : ℂ) ^ hamming (y + y') *
        (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y x * star (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y x') *
          star (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y' x *
            star (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ k' i y' x'))) =
        ((C.h : ℂ))⁻¹ * C.s * ∑ k', ∑ y, ∑ y', (z : ℂ) ^ hamming (y + y') * (w k' y * star (w k' y')) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun y' _ => ?_
      simp only [w, star_mul, star_star]
      ring
    simp only [Fintype.card_fin] at hdiam
    rw [hsum] at hdiam
    -- the realness of the quadratic forms
    have hreal : ∃ r : ℝ, ∑ k', ∑ y, ∑ y', (z : ℂ) ^ hamming (y + y') * (w k' y * star (w k' y')) =
        r := by
      choose r hr using fun k' => quad_real (w k') z
      exact ⟨∑ k', r k', by rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun k' _ => hr k'⟩
    obtain ⟨r, hr⟩ := hreal
    rw [hr] at hdiam
    have hQz := hQ z x x'
    unfold Q at hQz
    have hn := n_pos C
    have hh : (0 : ℝ) < C.h := by exact_mod_cast C.h_pos
    have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
    have hpow : (0 : ℝ) < 2 ^ C.e := by positivity
    have hΔ : realOppositeDiamond C.H (C.R z) (C.label.symm (i, C.base i, x, C.a₀))
        (C.label.symm (i, C.base i, x', C.a₀)) = n * ((1 + z) ^ (C.e - d) * (1 - z) ^ d) := by
      rw [div_eq_iff (by positivity)] at hQz
      rw [hQz]
      field_simp
      rfl
    rw [hΔ] at hdiam
    have hre : ((C.h : ℂ) ^ 2 * ((C.h : ℂ)⁻¹ * C.s * r)).re = C.h * C.s * r := by
      have : (C.h : ℂ) ^ 2 * ((C.h : ℂ)⁻¹ * C.s * r) = ((C.h * C.s * r : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [this, Complex.ofReal_re]
    rw [hre] at hdiam
    rw [hr]
    have hr' : r = n / (C.h * C.s) * ((1 + z) ^ (C.e - d) * (1 - z) ^ d) := by
      field_simp
      linarith
    rw [hr']
    simp only [lam]
    push_cast
    ring
  intro v hv
  have := wcoef_eq_zero_of_quadratic w _ d hd key k v hv
  have hw : w k = fun y => FactorAlgebra.Gm C.Hg C.p₀ C.a₀ i k x y *
      star (FactorAlgebra.Gm C.Hg C.p₀ C.a₀ i k x' y) := by
    funext y
    simp only [w, FactorAlgebra.gm_symm C.grid]
  rw [← hw]
  exact this

end ChartSetting

end SymPlGH.Hardness.Ordinary.Chart
