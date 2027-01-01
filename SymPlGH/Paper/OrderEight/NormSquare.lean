module

public import SymPlGH.Paper.OrderEight.Main

@[expose] public section

noncomputable section

/-!
# The order-eight theorem as a statement on squared absolute values

For every multigraph `G` with a plane drawing, loops and parallel edges allowed, the squared
absolute value of `Z_C(G)` is `0` or a power of two. This form avoids eighth roots of unity and
`√2`. It is equivalent to the value set `{0} ∪ {u (1 + i)^k : u⁴ = 1}` of `Z_C(G)`: the values are
Gaussian integers, and a Gaussian integer whose squared absolute value is `2^k` is a unit times
`(1 + i)^k`, since `1 + i` is, up to units, the only prime of `ℤ[i]` dividing `2`.

The same holds for `C ⊗ ε` and for the bipartite doubles of `C` and of `C ⊗ ε`.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example
open scoped QuadraticAlgebra

/-! ### Squared absolute values in `ℚ(i)` -/

theorem gaussI_mul_star : gaussI * star gaussI = 1 := by
  rw [star_gaussI, mul_neg, ← sq, gaussI_sq, neg_neg]

/-- A fourth root of unity of `ℚ(i)` has squared absolute value `1`. -/
theorem mul_star_eq_one_of_pow_four {u : GaussianRat} (hu : u ^ 4 = 1) : u * star u = 1 := by
  obtain ⟨j, rfl⟩ := eq_gaussI_pow hu
  rw [star_pow, ← mul_pow, gaussI_mul_star, one_pow]

theorem one_add_gaussI_mul_star : (1 + gaussI) * star (1 + gaussI) = 2 := by
  rw [star_add, star_one, star_gaussI]
  linear_combination (-1 : GaussianRat) * gaussI_sq

/-- **Squared absolute values of the value set**: a number `0` or `u (1 + i)^k` with `u⁴ = 1`
has squared absolute value `0` or `2^k`. -/
theorem IsGaussValue.mul_star {z : GaussianRat} (hz : IsGaussValue z) :
    z * star z = 0 ∨ ∃ k : ℕ, z * star z = 2 ^ k := by
  rcases hz with rfl | ⟨u, k, hu, rfl⟩
  · exact Or.inl (zero_mul _)
  · refine Or.inr ⟨k, ?_⟩
    rw [star_mul, star_pow]
    calc u * (1 + gaussI) ^ k * (star (1 + gaussI) ^ k * star u)
        = (u * star u) * ((1 + gaussI) ^ k * star (1 + gaussI) ^ k) := by ring
      _ = 2 ^ k := by
        rw [← mul_pow, mul_star_eq_one_of_pow_four hu, one_add_gaussI_mul_star, one_mul]

theorem toComplex_mul_star (z : GaussianRat) :
    toComplex (z * star z) = (Complex.normSq (toComplex z) : ℂ) := by
  rw [map_mul, toComplex_star, ← Complex.mul_conj]
  rfl

/-- The same in `ℂ`: a number of the value set has squared absolute value `0` or a power of
two. -/
theorem IsGaussValue.normSq {z : GaussianRat} (hz : IsGaussValue z) :
    Complex.normSq (toComplex z) = 0 ∨ ∃ k : ℕ, Complex.normSq (toComplex z) = 2 ^ k := by
  rcases hz.mul_star with h | ⟨k, h⟩
  · left
    have := toComplex_mul_star z
    rw [h, map_zero] at this
    exact_mod_cast this.symm
  · right
    refine ⟨k, ?_⟩
    have := toComplex_mul_star z
    rw [h, map_pow, map_ofNat] at this
    exact_mod_cast this.symm

/-! ### Gaussian integers -/

/-- The Gaussian integers `ℤ[i]` inside `ℚ(i)`: the numbers with integral coordinates. -/
def gaussInt : Subring GaussianRat where
  carrier := {z | ∃ a b : ℤ, z = ⟨a, b⟩}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c, by ext <;> (push_cast; simp; try ring)⟩
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ext <;> simp⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext <;> simp⟩

theorem gaussI_mem_gaussInt : gaussI ∈ gaussInt := ⟨0, 1, by ext <;> simp [gaussI]⟩

theorem ipow_mem_gaussInt (k : ZMod 4) : ipow k ∈ gaussInt :=
  Subring.pow_mem _ gaussI_mem_gaussInt _

theorem mk_mul_star (a b : ℤ) :
    (⟨a, b⟩ : GaussianRat) * star ⟨a, b⟩ = ⟨((a ^ 2 + b ^ 2 : ℤ) : ℚ), 0⟩ := by
  ext <;> (push_cast; simp; try ring)

/-- A Gaussian integer with squared absolute value `2^k` is a unit times `(1 + i)^k`. -/
theorem isGaussValue_of_sq_add_sq : ∀ (k : ℕ) (a b : ℤ), a ^ 2 + b ^ 2 = 2 ^ k →
    IsGaussValue ⟨a, b⟩
  | 0, a, b, h => by
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine Or.inr ⟨⟨a, b⟩, 0, ?_, by simp⟩
    interval_cases a <;> interval_cases b <;> norm_num at h
    · rw [show (⟨((-1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ : GaussianRat) = -1 by ext <;> simp]
      norm_num
    · rw [show (⟨((0 : ℤ) : ℚ), ((-1 : ℤ) : ℚ)⟩ : GaussianRat) = -gaussI by
        ext <;> simp [gaussI]]
      rw [neg_pow, gaussI_pow_four]; norm_num
    · rw [show (⟨((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : GaussianRat) = gaussI by ext <;> simp [gaussI]]
      exact gaussI_pow_four
    · rw [show (⟨((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)⟩ : GaussianRat) = 1 by ext <;> simp]
      norm_num
  | k + 1, a, b, h => by
    have hev : Even (a + b) := by
      have h2 : Even (a ^ 2 + b ^ 2) := ⟨2 ^ k, by rw [h]; ring⟩
      rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
      exact Int.even_add.mpr h2
    obtain ⟨m, hm⟩ := hev
    have hcd : m ^ 2 + (m - a) ^ 2 = 2 ^ k := by
      have : 2 * (m ^ 2 + (m - a) ^ 2) = 2 * 2 ^ k := by
        rw [← pow_succ', ← h]
        have hb : b = m + m - a := by linarith
        rw [hb]; ring
      linarith
    have ih := isGaussValue_of_sq_add_sq k m (m - a) hcd
    have e : (⟨a, b⟩ : GaussianRat) = (1 + gaussI) * ⟨((m : ℤ) : ℚ), ((m - a : ℤ) : ℚ)⟩ := by
      have hb : (b : ℚ) = m + m - a := by exact_mod_cast (by linarith : b = m + m - a)
      ext <;> (simp [gaussI, hb]; try ring)
    rw [e]
    exact IsGaussValue.one_add_gaussI.mul ih

/-- **The value set read on squared absolute values**: a Gaussian integer lies in
`{0} ∪ {u (1 + i)^k : u⁴ = 1}` exactly when its squared absolute value is `0` or a power of
two. -/
theorem isGaussValue_iff_mul_star {z : GaussianRat} (hz : z ∈ gaussInt) :
    IsGaussValue z ↔ z * star z = 0 ∨ ∃ k : ℕ, z * star z = 2 ^ k := by
  refine ⟨IsGaussValue.mul_star, ?_⟩
  obtain ⟨a, b, rfl⟩ := hz
  rw [mk_mul_star]
  rintro (h | ⟨k, h⟩)
  · have h0 : a ^ 2 + b ^ 2 = 0 := by
      have := congrArg QuadraticAlgebra.re h
      simp only [QuadraticAlgebra.re_zero] at this
      exact_mod_cast this
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    left; ext <;> simp
  · have hk : a ^ 2 + b ^ 2 = 2 ^ k := by
      rw [show (2 : GaussianRat) ^ k = ((2 ^ k : ℕ) : GaussianRat) by push_cast; rfl] at h
      have := congrArg QuadraticAlgebra.re h
      rw [QuadraticAlgebra.re_natCast] at this
      dsimp only at this
      exact_mod_cast this
    exact isGaussValue_of_sq_add_sq k a b hk

/-! ### The values are Gaussian integers -/

section Values

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

theorem partitionFunction_mem_gaussInt {q : ℕ} {M : Matrix (Fin q) (Fin q) GaussianRat}
    (hM : ∀ a b, M a b ∈ gaussInt) : partitionFunction G M ∈ gaussInt :=
  Subring.sum_mem _ fun _ _ => Subring.prod_mem _ fun _ _ => hM _ _

theorem orderEight_mem_gaussInt (a b : Fin 8) : orderEight a b ∈ gaussInt := ipow_mem_gaussInt _

/-! ### The theorem -/

/-- **The order-eight theorem, squared absolute values.** For every multigraph `G` with a plane
drawing, loops and parallel edges allowed, `|Z_C(G)|² ∈ {0} ∪ {2^k : k ≥ 0}`. -/
theorem orderEight_normSq (hG : G.IsPlane) :
    Complex.normSq (toComplex (partitionFunction G orderEight)) = 0 ∨
      ∃ k : ℕ, Complex.normSq (toComplex (partitionFunction G orderEight)) = 2 ^ k :=
  (orderEight_value G hG).normSq

/-- The same statement in `ℚ(i)`: `Z_C(G) · conj Z_C(G) ∈ {0} ∪ {2^k}`. -/
theorem orderEight_mul_star (hG : G.IsPlane) :
    partitionFunction G orderEight * star (partitionFunction G orderEight) = 0 ∨
      ∃ k : ℕ, partitionFunction G orderEight * star (partitionFunction G orderEight) = 2 ^ k :=
  (orderEight_value G hG).mul_star

/-- The two forms of the theorem agree: on every multigraph, `Z_C(G)` lies in
`{0} ∪ {u (1 + i)^k : u⁴ = 1}` exactly when `|Z_C(G)|² ∈ {0} ∪ {2^k}`. -/
theorem orderEight_isGaussValue_iff :
    IsGaussValue (partitionFunction G orderEight) ↔
      partitionFunction G orderEight * star (partitionFunction G orderEight) = 0 ∨
        ∃ k : ℕ, partitionFunction G orderEight * star (partitionFunction G orderEight) = 2 ^ k :=
  isGaussValue_iff_mul_star (partitionFunction_mem_gaussInt G orderEight_mem_gaussInt)

/-- `|Z_{C ⊗ ε}(G)|² ∈ {0} ∪ {2^k}` for every multigraph with a plane drawing. -/
theorem orderEightTwin_normSq (hG : G.IsPlane) :
    Complex.normSq (toComplex (partitionFunction G orderEightTwin)) = 0 ∨
      ∃ k : ℕ, Complex.normSq (toComplex (partitionFunction G orderEightTwin)) = 2 ^ k :=
  (orderEightTwin_value G hG).normSq

/-- `|Z(G)|² ∈ {0} ∪ {2^k}` for the bipartite double of `C`, on every multigraph with a plane
drawing. -/
theorem orderEightDouble_normSq (hG : G.IsPlane) :
    Complex.normSq (toComplex
        (partitionFunction G (Matrix.of orderEightDouble.interaction.table))) = 0 ∨
      ∃ k : ℕ, Complex.normSq (toComplex
        (partitionFunction G (Matrix.of orderEightDouble.interaction.table))) = 2 ^ k :=
  (orderEightDouble_values_of_parities fourCutsEven threeCutsDivisible G hG).normSq

/-- `|Z(G)|² ∈ {0} ∪ {2^k}` for the bipartite double of `C ⊗ ε`, on every multigraph with a
plane drawing. -/
theorem orderEightTwinDouble_normSq (hG : G.IsPlane) :
    Complex.normSq (toComplex
        (partitionFunction G (Matrix.of orderEightTwinDouble.interaction.table))) = 0 ∨
      ∃ k : ℕ, Complex.normSq (toComplex
        (partitionFunction G (Matrix.of orderEightTwinDouble.interaction.table))) = 2 ^ k :=
  (orderEightTwinDouble_values_of_parities fourCutsEven threeCutsDivisible G hG).normSq

end Values

end SymPlGH.Paper.OrderEight
