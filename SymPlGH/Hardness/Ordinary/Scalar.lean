module

public import SymPlGH.Hardness.Ordinary.Conditioning
public import SymPlGH.FiniteType.SheetAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Recovering the Boolean phases and the contradiction

Lemma 31.4, in array form.

The input is the conclusion of the grid theorem (Theorems 22.8 and 23.3) for the positive
deformation `C = M ∘ Y` of Lemma 31.4 (`GridData C`): simultaneous labels
`(a, s)` with one representative per label, `C(x,y) = λ θ_x θ_y H(a,b)
∏_ν κ_ν^{s_ν ⊕ u_ν}` and the moment law. With `M` of constant modulus
and `Y` positive:

* `GridData.M_entry`, `GridData.Y_eq` (Lemma 31.4): taking entrywise
  phases, `M(x,y) = μ θ_x θ_y H(a,b) ∏_ν ζ_ν^{s_ν ⊕ u_ν}` with
  `ζ_ν = κ_ν / |κ_ν|`, and `Y` depends only on the bits.
* `GridData.zeta_eq` (Lemma 31.4: each `ζ_ν = ± i`): from the
  orthogonality of the rows of `M` on one representative per class,
  comparing two rows with the same core label whose words differ only at
  `ν`.
* `GridData.toGradedSheet`: `M` has the shape required by the
  conditioning of Lemma 10.8.
* `scalar_contradiction` (Lemma 10.8, last paragraph): a zero-free actual
  binary `G` of `M`, a positive `L` constant on entries of `G` with
  root-of-unity ratios (the deformation `χ(G)`), and `Y = L Lᵀ`
  nonconstant are inconsistent. Rows of `L`, hence of `Y`, depend only on
  the core label by `conditioned_ratio_isOfFinOrder`, while `Y` depends
  only on the bits, so `Y` would be constant.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open Complex PlanarHom SymPlGH
open scoped ComplexConjugate Classical BigOperators

/-- A root of unity has norm one. -/
theorem IsTorsion.norm_eq_one {z : ℂ} (hz : IsTorsion z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, h⟩ := hz
  exact SymPlGH.Assembly.norm_eq_one_of_torsion hn h

/-- The conclusion of the grid theorem (Theorems 22.8 and 23.3) for a symmetric zero-free
matrix `C` on physical colours: simultaneous labels of the classes with
a representative for every label, the product form and the moment law
with one sign character per degree. -/
structure GridData {X : Type} [Fintype X] (C : Matrix X X ℂ) where
  m : ℕ
  e : ℕ
  core : X → Fin m
  bits : X → Fin e → ZMod 2
  lam : ℂ
  phase : X → ℂ
  H : Fin m → Fin m → ℂ
  kappa : Fin e → ℂ
  sign : ℕ → Fin e → ZMod 2
  rep : Fin m × (Fin e → ZMod 2) → X
  lam_ne_zero : lam ≠ 0
  phase_torsion : ∀ x, IsTorsion (phase x)
  H_torsion : ∀ a b, IsTorsion (H a b)
  kappa_ne_zero : ∀ ν, kappa ν ≠ 0
  entry : ∀ x y, C x y = lam * phase x * phase y * H (core x) (core y) *
    ∏ ν, kappa ν ^ (bits x ν + bits y ν).val
  moment : ∀ (l : ℕ) (a : Fin m) (s : Fin e → ZMod 2),
    ∑ x ∈ Finset.univ.filter (fun x => core x = a ∧ bits x = s), phase x ^ l =
      (∑ x ∈ Finset.univ.filter (fun x => core x = a ∧ bits x = 0), phase x ^ l) *
        ∏ ν, bitSign (sign l ν * s ν)
  rep_core : ∀ k, core (rep k) = k.1
  rep_bits : ∀ k, bits (rep k) = k.2

variable {X : Type} [Fintype X] {C M : Matrix X X ℂ} (D : GridData C)

/-- The phase `ζ_ν = κ_ν / |κ_ν|`. -/
def GridData.zeta (ν : Fin D.e) : ℂ := D.kappa ν / (‖D.kappa ν‖ : ℂ)

/-- Every grid modulus `‖κ_ν‖` is nonzero. -/
theorem GridData.norm_kappa_ne (ν : Fin D.e) : (‖D.kappa ν‖ : ℂ) ≠ 0 := by
  exact_mod_cast (norm_ne_zero_iff.mpr (D.kappa_ne_zero ν))

/-- Every grid phase `ζ_ν` has unit modulus. -/
theorem GridData.conj_zeta_mul (ν : Fin D.e) : conj (D.zeta ν) * D.zeta ν = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold GridData.zeta
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr (D.kappa_ne_zero ν))]
  norm_num

/-- The norm of a grid entry is `‖λ‖` times the product of the moduli raised to the bit sums. -/
theorem GridData.norm_entry (x y : X) :
    ‖C x y‖ = ‖D.lam‖ * ∏ ν, ‖D.kappa ν‖ ^ (D.bits x ν + D.bits y ν).val := by
  rw [D.entry, norm_mul, norm_mul, norm_mul, norm_mul, (D.phase_torsion x).norm_eq_one,
    (D.phase_torsion y).norm_eq_one, (D.H_torsion _ _).norm_eq_one, norm_prod]
  simp only [norm_pow, mul_one]

/-- **(for Lemma 31.4)**: the deformation is `|C| / ρ`, a function of the bits. -/
theorem GridData.Y_eq {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y) (x y : X) :
    Y x y = ‖D.lam‖ * (∏ ν, ‖D.kappa ν‖ ^ (D.bits x ν + D.bits y ν).val) / ρ := by
  have h := D.norm_entry x y
  rw [hC, norm_mul, hM, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hY x y)] at h
  rw [eq_div_iff hρ.ne']
  linarith [h]

/-- **(for Lemma 31.4)**: taking entrywise phases. -/
theorem GridData.M_entry {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y) (x y : X) :
    M x y = ((ρ : ℂ) * D.lam / (‖D.lam‖ : ℂ)) * D.phase x * D.phase y *
      D.H (D.core x) (D.core y) * ∏ ν, D.zeta ν ^ (D.bits x ν + D.bits y ν).val := by
  have hYx := D.Y_eq hρ hM hC hY x y
  have hY0 : (Y x y : ℂ) ≠ 0 := by exact_mod_cast (hY x y).ne'
  have hM' : M x y = C x y / (Y x y : ℂ) := by rw [hC, mul_div_cancel_right₀ _ hY0]
  rw [hM', hYx, D.entry]
  unfold GridData.zeta
  simp only [div_pow, Finset.prod_div_distrib]
  have hl : (‖D.lam‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr D.lam_ne_zero)
  have hk : (∏ ν, (‖D.kappa ν‖ : ℂ) ^ (D.bits x ν + D.bits y ν).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν _ => pow_ne_zero _ (D.norm_kappa_ne ν)
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp

/-! ### The Boolean phases are `± i` -/

/-- Twice a sum over Boolean vectors of a function of one coordinate is the number of vectors times
    the sum of its two values. -/
theorem sum_bool_coord {R : Type} [CommRing R] {e : ℕ} (ν : Fin e) (w : ZMod 2 → R) :
    2 * ∑ u : Fin e → ZMod 2, w (u ν) = (Fintype.card (Fin e → ZMod 2) : R) * (w 0 + w 1) := by
  have shift : ∑ u : Fin e → ZMod 2, w (u ν) = ∑ u : Fin e → ZMod 2, w (u ν + 1) := by
    refine (Equiv.sum_comp (Equiv.addRight (Pi.single ν (1 : ZMod 2) : Fin e → ZMod 2)) (fun u => w (u ν))).symm.trans ?_
    simp
  have pair : ∀ c : ZMod 2, w c + w (c + 1) = w 0 + w 1 := by
    intro c
    fin_cases c
    · rfl
    · change w 1 + w (1 + 1) = w 0 + w 1
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, add_comm]
  calc 2 * ∑ u : Fin e → ZMod 2, w (u ν)
      = ∑ u : Fin e → ZMod 2, w (u ν) + ∑ u : Fin e → ZMod 2, w (u ν + 1) := by
        rw [two_mul, ← shift]
    _ = ∑ u : Fin e → ZMod 2, (w 0 + w 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => pair _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A power of a unimodular number by a bit has unit modulus. -/
theorem zeta_pow_val_conj (z : ℂ) (hz : conj z * z = 1) (c : ZMod 2) :
    z ^ c.val * conj (z ^ c.val) = 1 := by
  rw [map_pow, ← mul_pow, mul_comm, hz, one_pow]

/-- The summand of the orthogonality of two rows whose words differ only at `ν`. -/
theorem GridData.row_term {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y)
    (a : Fin D.m) (ν : Fin D.e) (k : Fin D.m × (Fin D.e → ZMod 2)) :
    M (D.rep (a, 0)) (D.rep k) * conj (M (D.rep (a, Pi.single ν 1)) (D.rep k)) =
      ((ρ : ℂ) ^ 2 * D.phase (D.rep (a, 0)) * conj (D.phase (D.rep (a, Pi.single ν 1)))) *
        (D.zeta ν ^ (k.2 ν).val * conj (D.zeta ν ^ (1 + k.2 ν).val)) := by
  rw [D.M_entry hρ hM hC hY, D.M_entry hρ hM hC hY]
  simp only [D.rep_core, D.rep_bits, map_mul, map_prod, map_div₀, Complex.conj_ofReal]
  have hθ : conj (D.phase (D.rep k)) * D.phase (D.rep k) = 1 := (D.phase_torsion _).conj_mul_self
  have hH : conj (D.H a k.1) * D.H a k.1 = 1 := (D.H_torsion _ _).conj_mul_self
  have hl : conj D.lam * D.lam = (‖D.lam‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hl0 : (‖D.lam‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr D.lam_ne_zero)
  have hprod : (∏ μ, D.zeta μ ^ ((0 : Fin D.e → ZMod 2) μ + k.2 μ).val) *
      ∏ μ, conj (D.zeta μ ^ ((Pi.single ν 1 : Fin D.e → ZMod 2) μ + k.2 μ).val) =
      D.zeta ν ^ (k.2 ν).val * conj (D.zeta ν ^ (1 + k.2 ν).val) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_single ν]
    · simp
    · intro μ _ hμ
      simp only [Pi.zero_apply, zero_add, Pi.single_eq_of_ne hμ]
      exact zeta_pow_val_conj _ (D.conj_zeta_mul μ) _
    · intro h; exact absurd (Finset.mem_univ ν) h
  rw [← hprod]
  set P0 := ∏ μ, D.zeta μ ^ ((0 : Fin D.e → ZMod 2) μ + k.2 μ).val
  set P1 := ∏ μ, conj (D.zeta μ ^ ((Pi.single ν 1 : Fin D.e → ZMod 2) μ + k.2 μ).val)
  calc _ = (ρ : ℂ) ^ 2 * D.phase (D.rep (a, 0)) * conj (D.phase (D.rep (a, Pi.single ν 1))) *
        (P0 * P1) * ((conj D.lam * D.lam) / ((‖D.lam‖ : ℂ) ^ 2)) *
        (conj (D.phase (D.rep k)) * D.phase (D.rep k)) * (conj (D.H a k.1) * D.H a k.1) := by
        ring
    _ = _ := by rw [hθ, hH, hl, div_self (pow_ne_zero 2 hl0)]; ring


/-- `(i ^ r) ^ n = i ^ (r n)`. -/
theorem ipow_pow (r : ZMod 4) : ∀ n : ℕ, ipow r ^ n = ipow (r * (n : ZMod 4))
  | 0 => by simp [ipow_zero]
  | n + 1 => by rw [pow_succ, ipow_pow r n, ← ipow_add]; push_cast; ring_nf

/-- **Lemma 31.4, each `ζ_ν = ± i`**: two rows of `M` with the same core
label and words differing only at `ν` are orthogonal on one
representative per class; their inner product is a nonzero multiple of
`ζ_ν + ζ̄_ν`. -/
theorem GridData.zeta_eq {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y)
    (orth : ∀ x x', D.core x = D.core x' → D.bits x ≠ D.bits x' →
      ∑ k, M x (D.rep k) * conj (M x' (D.rep k)) = 0)
    (a : Fin D.m) (ν : Fin D.e) : ∃ r : ZMod 4, D.zeta ν = ipow r := by
  have hdiff : D.bits (D.rep (a, 0)) ≠ D.bits (D.rep (a, Pi.single ν 1)) := by
    rw [D.rep_bits, D.rep_bits]
    intro h
    have := congrFun h ν
    simp at this
  have h0 := orth _ _ (by rw [D.rep_core, D.rep_core]) hdiff
  simp only [D.row_term hρ hM hC hY a ν] at h0
  set c := (ρ : ℂ) ^ 2 * D.phase (D.rep (a, 0)) * conj (D.phase (D.rep (a, Pi.single ν 1)))
  set w : ZMod 2 → ℂ := fun u => D.zeta ν ^ u.val * conj (D.zeta ν ^ (1 + u).val)
  have hsum : ∑ k : Fin D.m × (Fin D.e → ZMod 2), c * w (k.2 ν) =
      c * ((D.m : ℂ) * ∑ u : Fin D.e → ZMod 2, w (u ν)) := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at h0
  have hc : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hρ.ne'))
      (D.phase_torsion _).ne_zero) ?_
    rw [map_ne_zero]; exact (D.phase_torsion _).ne_zero
  have hm : (D.m : ℂ) ≠ 0 := by
    have : 0 < D.m := Fin.pos a
    exact_mod_cast this.ne'
  have hS : ∑ u : Fin D.e → ZMod 2, w (u ν) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hm
      · exact h
  have hw := sum_bool_coord ν w
  rw [hS, mul_zero] at hw
  have hcard : (Fintype.card (Fin D.e → ZMod 2) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum0 : w 0 + w 1 = 0 := by
    rcases mul_eq_zero.mp hw.symm with h | h
    · exact absurd h hcard
    · exact h
  have hw0 : w 0 = conj (D.zeta ν) := by
    simp only [w, add_zero, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]
  have hw1 : w 1 = D.zeta ν := by
    simp only [w, ZMod.val_one, pow_one]
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_zero, pow_zero, map_one, mul_one]
  rw [hw0, hw1] at hsum0
  have hre : (D.zeta ν).re = 0 := by
    have := congrArg Complex.re hsum0
    simp at this
    linarith
  have hnorm := D.conj_zeta_mul ν
  rw [mul_comm, Complex.mul_conj] at hnorm
  have him : (D.zeta ν).im ^ 2 = 1 := by
    have : Complex.normSq (D.zeta ν) = 1 := by exact_mod_cast hnorm
    rw [Complex.normSq_apply, hre] at this
    nlinarith
  have him' : (D.zeta ν).im = 1 ∨ (D.zeta ν).im = -1 := by
    have : ((D.zeta ν).im - 1) * ((D.zeta ν).im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases him' with h | h
  · refine ⟨1, ?_⟩
    have hI1 : ipow 1 = I := by
      unfold ipow
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
    rw [hI1]
    apply Complex.ext <;> simp [hre, h]
  · refine ⟨3, ?_⟩
    have hI3 : ipow 3 = -I := by
      unfold ipow
      rw [show (3 : ZMod 4).val = 3 from rfl, pow_succ, I_sq]; ring
    rw [hI3]
    apply Complex.ext <;> simp [hre, h]

/-- The Boolean rotation `ζ_ν = i^{rot ν}`. -/
def GridData.rot {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y)
    (orth : ∀ x x', D.core x = D.core x' → D.bits x ≠ D.bits x' →
      ∑ k, M x (D.rep k) * conj (M x' (D.rep k)) = 0)
    (a : Fin D.m) (ν : Fin D.e) : ZMod 4 :=
  Classical.choose (D.zeta_eq hρ hM hC hY orth a ν)

/-- **For Lemma 31.4**: `M` has the graded shape required by the
conditioning. -/
def GridData.toGradedSheet {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y)
    (orth : ∀ x x', D.core x = D.core x' → D.bits x ≠ D.bits x' →
      ∑ k, M x (D.rep k) * conj (M x' (D.rep k)) = 0)
    (a : Fin D.m) : GradedSheet X M where
  m := D.m
  e := D.e
  core := D.core
  bits := D.bits
  scale := (ρ : ℂ) * D.lam / (‖D.lam‖ : ℂ)
  phase := D.phase
  H := D.H
  rot := D.rot hρ hM hC hY orth a
  sign := D.sign
  phase_torsion := D.phase_torsion
  entry x y := by
    rw [D.M_entry hρ hM hC hY x y]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun ν _ => ?_
    rw [Classical.choose_spec (D.zeta_eq hρ hM hC hY orth a ν), ipow_pow]
    rfl
  moment := D.moment

/-- **(Lemma 10.8), last paragraph**: the contradiction. `t` is a zero-free
actual binary of `M` at two marks, `L` the positive deformation, constant
on entries of `t` with root-of-unity ratios, and `Y = L Lᵀ` is
nonconstant. -/
theorem scalar_contradiction {ρ : ℝ} (hρ : 0 < ρ) (hM : ∀ x y, ‖M x y‖ = ρ) {Y : X → X → ℝ}
    (hC : ∀ x y, C x y = M x y * (Y x y : ℂ)) (hY : ∀ x y, 0 < Y x y)
    (orth : ∀ x x', D.core x = D.core x' → D.bits x ≠ D.bits x' →
      ∑ k, M x (D.rep k) * conj (M x' (D.rep k)) = 0)
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E)
    (zeroFree : ∀ x y, boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y] ≠ 0)
    (L : X → X → ℝ)
    (hL : ∀ x y x' y', IsOfFinOrder (boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y] /
      boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x', y']) → L x y = L x' y')
    (hYL : ∀ x y, Y x y = ∑ z, L x z * L y z)
    (nonconstant : ∃ x y x' y', Y x y ≠ Y x' y') : False := by
  obtain ⟨x0, y0, x1, y1, hne⟩ := nonconstant
  let a := D.core x0
  let F := D.toGradedSheet hρ hM hC hY orth a
  -- rows of `L` depend only on the core label
  have hLrow : ∀ x x' z, D.core x = D.core x' → L x z = L x' z := by
    intro x x' z h
    apply hL
    apply conditioned_ratio_isOfFinOrder F G
    · intro i
      fin_cases i
      · exact h
      · rfl
    · exact zeroFree x z
    · exact zeroFree x' z
  have hYcore : ∀ x x' y y', D.core x = D.core x' → D.core y = D.core y' →
      Y x y = Y x' y' := by
    intro x x' y y' hx hy
    rw [hYL, hYL]
    exact Finset.sum_congr rfl fun z _ => by rw [hLrow x x' z hx, hLrow y y' z hy]
  have hYbits : ∀ x x' y y', D.bits x = D.bits x' → D.bits y = D.bits y' →
      Y x y = Y x' y' := by
    intro x x' y y' hx hy
    rw [D.Y_eq hρ hM hC hY, D.Y_eq hρ hM hC hY, hx, hy]
  apply hne
  let z0 := D.rep (D.core x0, D.bits x1)
  let w0 := D.rep (D.core y0, D.bits y1)
  calc Y x0 y0 = Y z0 w0 :=
        hYcore _ _ _ _ (D.rep_core (D.core x0, D.bits x1)).symm (D.rep_core (D.core y0, D.bits y1)).symm
    _ = Y x1 y1 := hYbits _ _ _ _ (D.rep_bits (D.core x0, D.bits x1)) (D.rep_bits (D.core y0, D.bits y1))


/-- **(Lemma 6.5), last paragraph**: the Gram `Y = L Lᵀ` of a real matrix with
constant column sums and two distinct entries is nonconstant. -/
theorem gram_nonconstant {X' Z : Type} [Fintype X'] [Fintype Z] (L : X' → Z → ℝ)
    (hcol : ∀ y y', ∑ x, L x y = ∑ x, L x y')
    (hdist : ∃ x y x' y', L x y ≠ L x' y') :
    ∃ x y x' y', ∑ z, L x z * L y z ≠ ∑ z, L x' z * L y' z := by
  by_contra hall
  push Not at hall
  obtain ⟨x0, y0, x1, y1, hne⟩ := hdist
  have hrow : ∀ x z, L x z = L x0 z := by
    intro x z
    have hsq : ∑ w, (L x w - L x0 w) ^ 2 = 0 := by
      have e : ∑ w, (L x w - L x0 w) ^ 2 =
          ∑ w, L x w * L x w - 2 * ∑ w, L x w * L x0 w + ∑ w, L x0 w * L x0 w := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, hall x x x x0, hall x0 x0 x x0]
      ring
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (L x w - L x0 w))).mp
      hsq z (Finset.mem_univ z)
    nlinarith [sq_nonneg (L x z - L x0 z)]
  have hcard : (0 : ℝ) < Fintype.card X' := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x0⟩
  have hconst : ∀ y y', L x0 y = L x0 y' := by
    intro y y'
    have := hcol y y'
    simp only [hrow _ y, hrow _ y', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact mul_left_cancel₀ hcard.ne' this
  apply hne
  rw [hrow x0 y0, hrow x1 y1, hconst y0 y1]

end SymPlGH.Hardness.Ordinary
