module

public import SymPlGH.Problem.TriangleZigzagColumnNormalization
public import SymPlGH.Problem.TriangleZigzagCubeReadout
public import SymPlGH.Problem.StarCubeMixedValue

/-!
# Actual prism columns from the Fourier star

The two conjugated phases reuse the original local star. The
coprime square transports its zero entries and applies the same
square to each summand of its Fourier table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators ComplexConjugate Matrix Classical

variable {q : ℕ} {P : Presentation q q}
variable {A I : Type*} [AddCommGroup A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- Normalized actual prism columns inherit the three support
restrictions of the star. -/
theorem cubeColumnSupport_of_star
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : StarCube.CubeStarSupport (universalStar H) row₁ row₂ row₃) :
    CubeColumnSupport (normalizedColumnTable P period) row₁ row₂ row₃ := by
  constructor
  · intro a b c outside
    apply embed.injective
    rw [embed_normalizedColumnTable_one embed H entry period odd.pos torsion, map_zero]
    exact (universalStar_entrywisePower_eq_zero_iff H period 2 odd.pos odd.coprime_two_left torsion _ _ _).mpr
      (support.third a b c outside)
  · intro b c a outside
    apply embed.injective
    rw [embed_normalizedColumnTable_two embed H entry period odd.pos torsion,
      universalStar_swap_outer H (row₃ c) (row₂ b) a, support.first a b c outside, map_zero, map_zero]
  · intro c a b outside
    apply embed.injective
    rw [embed_normalizedColumnTable_zero embed H entry period odd.pos torsion,
      universalStar_swap_outer H (row₃ c) b (row₁ a), support.second a b c outside, map_zero, map_zero]

/-- The local Fourier values of the universal star determine the
three exact normalized prism tables. -/
theorem cubeColumnValues_of_fourier
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (phase : I → ℂ) (phasePeriod : ∀ i, phase i ^ period = 1) (ambientPeriod : ∀ u : A, period • u = 0)
    (values : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val)) :
    CubeColumnValues embed (normalizedColumnTable P period) row₁ row₂ row₃ spectrum phase := by
  constructor
  · intro a b c
    let u := (2 : ℕ) • b.val - a.val - c.val
    let f (i : I) := phase i * spectrum i u
    let scale := (Fintype.card I : ℚ)⁻¹
    have roots (i : I) : f i ^ period = 1 := by
      simp only [f, mul_pow, phasePeriod, one_mul, ← AddChar.map_nsmul_eq_pow, ambientPeriod, AddChar.map_zero_eq_one]
    have read : universalStar H (row₁ a) (row₂ b) (row₃ c) = (scale : ℂ) * ∑ i, f i := by
      rw [values, spectrumAverage, spectrumSum, div_eq_mul_inv]
      dsimp only [scale, f, u]
      rw [Rat.cast_inv, Rat.cast_natCast, mul_comm]
    rw [embed_normalizedColumnTable_one embed H entry period odd.pos torsion]
    rw [(universalStar_entrywisePower_eq_rootSum_iff H period 2 odd.pos odd.coprime_two_left
      torsion (row₁ a) (row₂ b) (row₃ c) scale f roots).mpr read]
    simp only [scale, f, u, spectrumAverage, spectrumSum, div_eq_mul_inv, Rat.cast_inv, Rat.cast_natCast,
      AddChar.map_nsmul_eq_pow, mul_pow, mul_comm]
  · intro b c a
    rw [embed_normalizedColumnTable_two embed H entry period odd.pos torsion,
      universalStar_swap_outer H (row₃ c) (row₂ b) (row₁ a), values]
    rw [show (2 : ℕ) • b.val - a.val - c.val = 2 • b.val - c.val - a.val by abel]
  · intro c a b
    rw [embed_normalizedColumnTable_zero embed H entry period odd.pos torsion,
      universalStar_swap_outer H (row₃ c) (row₂ b) (row₁ a), values]
    rw [show (2 : ℕ) • b.val - a.val - c.val = 2 • b.val - c.val - a.val by abel]

end SymPlGH.TwoSorted.TriangleZigzag
