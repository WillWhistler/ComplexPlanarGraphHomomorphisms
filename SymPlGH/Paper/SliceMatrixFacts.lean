module

public import SymPlGH.Hardness.Ordinary.Channel.Level
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The diagonal of `Y₂` and the slices under signs and tensor products

Section 33.1 of the paper works with a symmetric Hadamard matrix `U` of order
`m_U` with an arbitrary diagonal, its slices

  `S_a(a'', a') = m_U^{-1/2} conj U(a'', a'') U(a'', a) U(a'', a') conj U(a, a')`

and the matrix `Y₂(U)`, which in the library is `bTwo` (the Gram form of the
second power of the average over the slices).

* The diagonal of `Y₂` (the step after Lemma 33.2): every diagonal entry of
  `Y₂(U)` is `1`, for every symmetric Hadamard `U`, whatever its diagonal
  (`bTwo_self_of_symmetric`, `bTwoRe_self_of_symmetric`). The proof gauges `U`
  to unit diagonal by square roots of its diagonal entries; `Y₂` does not
  change (`bTwo_gauge`, Lemma 33.3).
* The slices themselves (the step after Lemma 33.3): the matrix
  `c₀ γ_a γ_{a'} U(a, a')` with `|c₀| = |γ_a| = 1` has the same slices as `U`
  (`triangleSlice_gauge`), and the slices of `U ⊗ V` are the tensor products
  of a slice of `U` and a slice of `V` (`triangleSlice_kronecker`).
  `triangleSlice` is the normalised slice of the display above; for a
  symmetric `U` it is `m_U^{-1/2}` times the entrywise conjugate of the
  unnormalised library slice `slice` (`triangleSlice_eq_smul_map_star_slice`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SliceFacts

open Matrix SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix Kronecker ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The matrix `c₀ γ_a γ_{a'} H(a, a')` of the library (`Channel.gauge`). -/
local notation "gaugeM" => SymPlGH.Hardness.Ordinary.Channel.gauge

omit [Fintype ι] in
theorem channelGauge_apply (k : ℂ) (g : ι → ℂ) (H : Matrix ι ι ℂ) (a b : ι) :
    gaugeM k g H a b = k * g a * H a b * g b := rfl

/-! ### The gauge of a Hadamard matrix -/

/-- The matrix `c₀ γ_a γ_{a'} H(a, a')` with numbers `c₀`, `γ_a` of absolute
value one is again a Hadamard matrix. -/
theorem isHadamard_gauge [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) {k : ℂ}
    {g : ι → ℂ} (hk : star k * k = 1) (hg : ∀ a, star (g a) * g a = 1) :
    (gaugeM k g H).IsHadamard := by
  have unitG (a : ι) : g a ∈ unitary ℂ := by
    rw [Unitary.mem_iff]; exact ⟨hg a, by rw [mul_comm]; exact hg a⟩
  have unitK : k ∈ unitary ℂ := by
    rw [Unitary.mem_iff]; exact ⟨hk, by rw [mul_comm]; exact hk⟩
  have entry (a b : ι) : gaugeM k g H a b ∈ unitary ℂ := by
    simp only [channelGauge_apply]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ unitK (unitG a))
      (hH.apply_mem a b)) (unitG b)
  have card_ne : ((Fintype.card ι : ℕ) : ℂ) ≠ 0 ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hmul : gaugeM k g H * (gaugeM k g H)ᴴ = (Fintype.card ι : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext a b
    have hHab := congrFun (congrFun hH.mul_conjTranspose a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hHab ⊢
    have e (c : ι) : gaugeM k g H a c * star (gaugeM k g H b c) =
        (star k * k) * (g a * star (g b)) * (H a c * star (H b c)) * (star (g c) * g c) := by
      simp only [channelGauge_apply, star_mul']
      ring
    rw [Finset.sum_congr rfl fun c _ => e c]
    simp only [hk, hg, mul_one, one_mul]
    rw [← Finset.mul_sum, hHab]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, mul_comm (g a) (star (g a)), hg a, one_mul]
    · simp only [hab, ite_false, mul_zero]
  rcases card_ne with hc | hc
  · exact IsHadamard.of_mul_conjTranspose entry hmul (isRegular_iff_ne_zero.mpr hc)
  · refine ⟨entry, hmul, ?_⟩
    ext a
    exact hc.elim a

/-! ### The diagonal of `Y₂` -/

/-- **The diagonal of `Y₂`** (the step after Lemma 33.2): for a symmetric
Hadamard matrix `U` with any diagonal, every diagonal entry of `Y₂(U)` is
`1`. -/
theorem bTwo_self_of_symmetric [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U.IsHadamard)
    (symm : ∀ a b, U a b = U b a) (a : ι) : bTwo U a a = 1 := by
  -- square roots of the conjugate diagonal entries
  let g : ι → ℂ := fun x => (star (U x x)) ^ ((2 : ℕ)⁻¹ : ℂ)
  have gsq (x : ι) : g x * g x = star (U x x) := by
    have h := Complex.cpow_nat_inv_pow (star (U x x)) (n := 2) two_ne_zero
    rw [pow_two] at h
    exact h
  have unitU (x y : ι) : star (U x y) * U x y = 1 :=
    Unitary.star_mul_self_of_mem (hU.apply_mem x y)
  have hg (x : ι) : star (g x) * g x = 1 := by
    have n1 : Complex.normSq (g x) * Complex.normSq (g x) = 1 := by
      rw [← map_mul, gsq x]
      have h := congrArg Complex.normSq (unitU x x)
      rw [map_mul, map_one, Complex.star_def, Complex.normSq_conj] at h
      have h' : Complex.normSq (U x x) = 1 := by nlinarith [Complex.normSq_nonneg (U x x)]
      rw [Complex.star_def, Complex.normSq_conj, h']
    have n2 : Complex.normSq (g x) = 1 := by nlinarith [Complex.normSq_nonneg (g x)]
    rw [mul_comm]
    change g x * (starRingEnd ℂ) (g x) = 1
    rw [Complex.mul_conj, n2, Complex.ofReal_one]
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  have hG := isHadamard_gauge hU hk hg
  have symmG (x y : ι) : gaugeM 1 g U x y = gaugeM 1 g U y x := by
    simp only [channelGauge_apply, symm x y]
    ring
  have diagG (x : ι) : gaugeM 1 g U x x = 1 := by
    simp only [channelGauge_apply, one_mul]
    rw [mul_assoc, mul_comm (U x x), ← mul_assoc, gsq x, unitU x x]
  rw [← bTwo_gauge hk hg U a a]
  exact bTwo_self_general hG symmG diagG a

/-- The diagonal of `Y₂` in its real form `bTwoRe`. -/
theorem bTwoRe_self_of_symmetric {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U.IsHadamard) (symm : ∀ a b, U a b = U b a) (a : ι) : bTwoRe U a a = 1 := by
  simp [bTwoRe, bTwo_self_of_symmetric hU symm a]

/-! ### The normalised slices -/

/-- **The slices** of Section 33.1:
`S_a(a'', a') = m^{-1/2} conj U(a'', a'') U(a'', a) U(a'', a') conj U(a, a')`,
`m` the order of `U`. -/
def triangleSlice (U : Matrix ι ι ℂ) (a : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a'' a' => ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
    (star (U a'' a'') * U a'' a * U a'' a' * star (U a a'))

theorem triangleSlice_apply (U : Matrix ι ι ℂ) (a a'' a' : ι) :
    triangleSlice U a a'' a' = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ *
      (star (U a'' a'') * U a'' a * U a'' a' * star (U a a')) := rfl

/-- For a symmetric `U` the normalised slice is `m^{-1/2}` times the entrywise
conjugate of the unnormalised slice `slice`. -/
theorem triangleSlice_eq_smul_map_star_slice {U : Matrix ι ι ℂ} (symm : ∀ a b, U a b = U b a)
    (a : ι) :
    triangleSlice U a = ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)⁻¹ • (slice U a).map star := by
  ext a'' a'
  simp only [triangleSlice_apply, Matrix.smul_apply, Matrix.map_apply, slice_apply, star_mul',
    star_star, smul_eq_mul, symm a a'']

/-- **The slices themselves**, signs (the step after Lemma 33.3): the matrix
with entries `c₀ γ_a γ_{a'} U(a, a')`, where `c₀` and all `γ_a` have absolute
value one, has the same slices as `U`. -/
theorem triangleSlice_gauge {k : ℂ} {g : ι → ℂ} (hk : star k * k = 1)
    (hg : ∀ a, star (g a) * g a = 1) (U : Matrix ι ι ℂ) (a : ι) :
    triangleSlice (gaugeM k g U) a = triangleSlice U a := by
  ext a'' a'
  simp only [triangleSlice_apply, channelGauge_apply, star_mul']
  congr 1
  have e : star k * star (g a'') * star (U a'' a'') * star (g a'') * (k * g a'' * U a'' a * g a) *
      (k * g a'' * U a'' a' * g a') * (star k * star (g a) * star (U a a') * star (g a')) =
      (star k * k) ^ 2 * (star (g a'') * g a'') ^ 2 * (star (g a) * g a) *
        (star (g a') * g a') * (star (U a'' a'') * U a'' a * U a'' a' * star (U a a')) := by ring
  rw [e, hk, hg a'', hg a, hg a']
  ring

/-- **The slices themselves**, tensor products (the step after Lemma 33.3):
the slices of `U ⊗ V` are the tensor products of a slice of `U` and a slice
of `V`. -/
theorem triangleSlice_kronecker (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a : ι) (b : κ) :
    triangleSlice (U ⊗ₖ V) (a, b) = triangleSlice U a ⊗ₖ triangleSlice V b := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [triangleSlice_apply, Matrix.kronecker_apply, Fintype.card_prod, Nat.cast_mul,
    star_mul']
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  ring

end SymPlGH.Paper.SliceFacts
