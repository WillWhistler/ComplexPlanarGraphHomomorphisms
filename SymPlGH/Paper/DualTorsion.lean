module

public import SymPlGH.Paper.FiniteTypeBothWays
public import SymPlGH.Evaluation.Parity.Lambda

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dual is torsion (Lemma 16.5)

Let `H` be a symmetric matrix of order `m` with entries of absolute value one,
and let `Λ` be a matrix in the star–triangle relation with `H` (Lemma 16.4),
for instance a dual of `H`. The slice `S_a` is `m^{-1/2} Δ_a H Δ̄_a` for the
diagonal matrix `Δ_a` of the entries `H(a'', a)`, and it is `V diag(Λ(a, ·)) Vᴴ`
for the unitary matrix `V = conj (m^{-1/2} Λ)`. So for every `r` the `r`th
powers of the entries of `Λ` are all equal if and only if `H^r` is a scalar
matrix (`pow_entries_eq_iff_pow_scalar`); finite type is not used.

**Lemma 16.5** (`dual_torsion`): if the ordinary sheet has finite type, some
power `H^r`, `r ≥ 1`, of its factor is a scalar matrix; for every factor that
has a dual `Λ` and every `r ≥ 1`, the `r`th powers of the entries of `Λ` are all
equal if and only if `H^r` is a scalar matrix; and at finite type any two
entries of a dual differ by a root of unity.
-/

noncomputable section

namespace SymPlGH.Paper.DualTorsion

open SymPlGH.Paper.StarTriangle SymPlGH.Paper.FiniteTypeBothWays
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {m : ℕ}

/-- The slice as a diagonal conjugate of `H`. -/
theorem slice_eq_diag (H : Matrix (Fin m) (Fin m) ℂ) (symm : ∀ a b, H a b = H b a)
    (a : Fin m) :
    slice H a = (rootOrder m)⁻¹ •
      (Matrix.diagonal (fun j => H j a) * H * Matrix.diagonal (fun j => star (H j a))) := by
  ext i j
  simp only [slice, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, symm a j]

theorem diag_star_mul_diag (H : Matrix (Fin m) (Fin m) ℂ) (unit : ∀ a b, ‖H a b‖ = 1)
    (a : Fin m) :
    Matrix.diagonal (fun j => star (H j a)) * Matrix.diagonal (fun j => H j a) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  rw [mul_comm]
  exact mul_star_of_norm (unit j a)

theorem diag_mul_diag_star (H : Matrix (Fin m) (Fin m) ℂ) (unit : ∀ a b, ‖H a b‖ = 1)
    (a : Fin m) :
    Matrix.diagonal (fun j => H j a) * Matrix.diagonal (fun j => star (H j a)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  exact mul_star_of_norm (unit j a)

/-- Powers of a slice: `S_a^r = m^{-r/2} Δ_a H^r Δ̄_a`. -/
theorem slice_pow (H : Matrix (Fin m) (Fin m) ℂ) (symm : ∀ a b, H a b = H b a)
    (unit : ∀ a b, ‖H a b‖ = 1) (a : Fin m) (r : ℕ) :
    slice H a ^ r = ((rootOrder m)⁻¹) ^ r •
      (Matrix.diagonal (fun j => H j a) * H ^ r * Matrix.diagonal (fun j => star (H j a))) := by
  induction r with
  | zero =>
    simp only [pow_zero, one_smul, Matrix.mul_one]
    exact (diag_mul_diag_star H unit a).symm
  | succ r ih =>
    rw [pow_succ, ih, slice_eq_diag H symm, smul_mul_smul_comm, ← pow_succ]
    congr 1
    have hd := diag_star_mul_diag H unit a
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), hd, Matrix.one_mul,
      ← Matrix.mul_assoc, pow_succ]

/-- The unitary matrix `V = conj (m^{-1/2} Λ)` of the eigenbasis of the slices. -/
abbrev eigenbasis (Λ : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (((rootOrder m)⁻¹ • Λ).map star)

theorem eigenbasis_unitary {H Λ : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m)
    (h : StarTriangleRel H Λ) : (eigenbasis Λ)ᴴ * eigenbasis Λ = 1 := by
  have hU := h.unitary hm0
  have hU' := mul_eq_one_comm.mp hU
  set U := (rootOrder m)⁻¹ • Λ
  have e : (eigenbasis Λ)ᴴ * eigenbasis Λ = (Uᴴ * U)ᵀ := by
    ext i j
    simp only [eigenbasis, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      star_star, Matrix.transpose_apply, U]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, hU, Matrix.transpose_one]

/-- The spectral form of a slice: `S_a = V diag(Λ(a, ·)) Vᴴ`. -/
theorem slice_eq_spectral {H Λ : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m)
    (h : StarTriangleRel H Λ) (a : Fin m) :
    slice H a = eigenbasis Λ * Matrix.diagonal (fun α => Λ a α) * (eigenbasis Λ)ᴴ := by
  have hs0 : rootOrder m ≠ 0 := rootOrder_ne_zero hm0
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp only [slice, Matrix.of_apply, eigenbasis, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_star,
    star_mul', star_inv₀, star_rootOrder]
  rw [h.2.2 a j i, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- **The second assertion of Lemma 16.5**: for a symmetric `H` with entries of
absolute value one and a matrix `Λ` in the star–triangle relation with it, and
for every `r`, the `r`th powers of the entries of `Λ` are all equal if and only
if `H^r` is a scalar matrix. -/
theorem pow_entries_eq_iff_pow_scalar (H Λ : Matrix (Fin m) (Fin m) ℂ)
    (symm : ∀ a b, H a b = H b a) (unit : ∀ a b, ‖H a b‖ = 1) (h : StarTriangleRel H Λ)
    (r : ℕ) :
    (∀ a α b β, Λ a α ^ r = Λ b β ^ r) ↔
      ∃ s : ℂ, H ^ r = s • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm0
  · subst hm
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ a => a.elim0⟩
  have hs0 : rootOrder m ≠ 0 := rootOrder_ne_zero hm0
  have hV := eigenbasis_unitary hm0 h
  have hV' : eigenbasis Λ * (eigenbasis Λ)ᴴ = 1 := mul_eq_one_comm.mp hV
  -- `diag(Λ(a,·))^r = Vᴴ S_a^r V`
  have hdiag : ∀ a, (Matrix.diagonal fun α => Λ a α) ^ r =
      (eigenbasis Λ)ᴴ * slice H a ^ r * eigenbasis Λ := by
    intro a
    rw [slice_eq_spectral hm0 h a, conj_pow _ _ hV]
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  -- `H^r = Δ̄_a (m^{r/2} S_a^r) Δ_a`
  have hH : ∀ a, H ^ r = (rootOrder m) ^ r •
      (Matrix.diagonal (fun j => star (H j a)) * slice H a ^ r *
        Matrix.diagonal (fun j => H j a)) := by
    intro a
    rw [slice_pow H symm unit a r, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hs0, one_pow, one_smul]
    simp only [← Matrix.mul_assoc, diag_star_mul_diag H unit a, Matrix.one_mul]
    rw [Matrix.mul_assoc, diag_star_mul_diag H unit a, Matrix.mul_one]
  constructor
  · intro heq
    let a0 : Fin m := ⟨0, hm0⟩
    refine ⟨(rootOrder m) ^ r * Λ a0 a0 ^ r, ?_⟩
    have hd : (Matrix.diagonal fun α => Λ a0 α) ^ r =
        (Λ a0 a0 ^ r) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [Matrix.diagonal_pow]
      ext i j
      simp only [Matrix.diagonal_apply, Pi.pow_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp [heq a0 i a0 a0]
    have hS : slice H a0 ^ r = (Λ a0 a0 ^ r) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      have back : slice H a0 ^ r =
          eigenbasis Λ * ((eigenbasis Λ)ᴴ * slice H a0 ^ r * eigenbasis Λ) * (eigenbasis Λ)ᴴ := by
        simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
        rw [Matrix.mul_assoc, hV', Matrix.mul_one]
      rw [back, ← hdiag a0, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV']
    rw [hH a0, hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      diag_star_mul_diag H unit a0, smul_smul]
  · rintro ⟨s, hs⟩ a α b β
    have hS : ∀ a, slice H a ^ r = ((rootOrder m)⁻¹ ^ r * s) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      intro a
      rw [slice_pow H symm unit a r, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        diag_mul_diag_star H unit a, smul_smul]
    have entry : ∀ a α, Λ a α ^ r = (rootOrder m)⁻¹ ^ r * s := by
      intro a α
      have e := hdiag a
      rw [hS a, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV, Matrix.diagonal_pow] at e
      have := congrFun (congrFun e α) α
      simpa [Matrix.diagonal_apply] using this
    rw [entry, entry]

/-- **Lemma 16.5** (the dual is torsion). Let `D` be an ordinary sheet whose
factor `H` has unit diagonal. If `D` has finite type, there is `r ≥ 1` with
`H^r` a scalar matrix. For every dual `Λ` of `H`, of finite type or not, and
every `r ≥ 1`, the `r`th powers of the entries of `Λ` are all equal if and only
if `H^r` is a scalar matrix. And at finite type, for `m ≥ 2`, any two entries of
a dual differ by a root of unity. -/
theorem dual_torsion {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) :
    ((EdgeProblem.ordinary P).FRT →
        ∃ r, 1 ≤ r ∧ ∃ s : ℂ, L.core ^ r = s • (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ∧
      (∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ, IsDual L.core Λ → ∀ r, 1 ≤ r →
        ((∀ a α b β, Λ a α ^ r = Λ b β ^ r) ↔
          ∃ s : ℂ, L.core ^ r = s • (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) ∧
      ((EdgeProblem.ordinary P).FRT → 2 ≤ L.order →
        ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ, IsDual L.core Λ →
          ∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1) := by
  have symm : ∀ a b, L.core a b = L.core b a := (triangleDataOfLift L hdiag).symmetric
  have unit : ∀ a b, ‖L.core a b‖ = 1 := fun a b =>
    norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b)
  refine ⟨fun frt => ?_, fun Λ hΛ r _ => pow_entries_eq_iff_pow_scalar L.core Λ symm unit hΛ.1 r,
    fun frt h2 Λ hΛ => dual_ratio_torsion L hdiag h2 frt hΛ⟩
  obtain ⟨p, hp, μ, hμ⟩ := core_pow_scalar_of_frt hdiag frt
  exact ⟨p, hp, μ, hμ⟩

end SymPlGH.Paper.DualTorsion
