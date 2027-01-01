module

public import SymPlGH.Paper.Section35Coordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The saturated form and the middle matrices (Lemma 35.3)

Lemma 35.3 as printed. In a factor form of an extremal pump (`FactorForm`) the core is
`H(a, a') = mid_{gg'}(X, X') U⁰_{gX;g'}(k) U⁰_{g'X';g}(k')` for `a = (g, X, k)`, `a' = (g', X', k')`,
with the *middle matrices* `mid_{gg'}((p, s), (p', s')) = β_{gg'}(p, s) V⁰_{gg'}(p, p') Σ⁰_{gg'}(s, s')
β'_{gg'}(p', s')`, where `β'_{gg'}(p', s') = β_{g'g}(p', s')`. All factors have absolute value one;
the middle matrices, the matrices `V⁰_{gg'}`, `Σ⁰_{gg'}` and `U⁰_{gX}` have orthogonal rows;
`mid_{g'g} = mid_{gg'}ᵀ`; one row of each `U⁰_{gX}` consists of ones; and `Σ⁰_{gg'}` is graded.

* `FactorForm.mid`: the middle matrices.
* `FactorForm.factor_mid`: the saturated form (35.saturated-form).
* `FactorForm.mid_unit`, `FactorForm.mid_orthogonal`, `FactorForm.mid_transpose`.
* `Coordinates.lemma_35_3`: the lemma.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace FactorForm

variable (F : FactorForm P L X)

/-- **The middle matrix** `mid_{gg'}((p, s), (p', s')) = β_{gg'}(p, s) V⁰_{gg'}(p, p') Σ⁰_{gg'}(s, s')
β_{g'g}(p', s')` of a pair of outer labels, of order `r = s · 2^e`. -/
def mid (i j : Fin F.h) : Matrix (Fin F.s × Cube F.e) (Fin F.s × Cube F.e) ℂ :=
  fun x y => F.γ i j x * F.A i j x.1 y.1 * F.B i j x.2 y.2 * F.γ j i y

/-- **The saturated form** (35.saturated-form): `H(a, a') = mid_{gg'}(X, X') U⁰_{gX;g'}(k)
U⁰_{g'X';g}(k')`. -/
theorem factor_mid (u v : Fin L.order) :
    L.core u v = F.mid (F.label u).1 (F.label v).1 ((F.label u).2.1, (F.label u).2.2.1)
        ((F.label v).2.1, (F.label v).2.2.1) *
      F.U (F.label u).1 ((F.label u).2.1, (F.label u).2.2.1) (F.label u).2.2.2 (F.label v).1 *
      F.U (F.label v).1 ((F.label v).2.1, (F.label v).2.2.1) (F.label v).2.2.2 (F.label u).1 := by
  rw [F.factor u v]
  simp only [mid]

/-- The entries of a middle matrix have absolute value one. -/
theorem mid_unit (i j : Fin F.h) (x y : Fin F.s × Cube F.e) :
    star (F.mid i j x y) * F.mid i j x y = 1 := by
  simp only [mid, star_mul']
  calc _ = (star (F.γ i j x) * F.γ i j x) * (star (F.A i j x.1 y.1) * F.A i j x.1 y.1) *
        (star (F.B i j x.2 y.2) * F.B i j x.2 y.2) * (star (F.γ j i y) * F.γ j i y) := by ring
    _ = 1 := by rw [F.γ_unit, F.A_unit, F.B_unit, F.γ_unit]; ring

/-- `mid_{g'g} = mid_{gg'}ᵀ`. -/
theorem mid_transpose (i j : Fin F.h) : F.mid j i = (F.mid i j)ᵀ := by
  ext x y
  simp only [mid, Matrix.transpose_apply, F.A_transpose i j, F.B_transpose i j]
  ring

omit F in
theorem mul_star_unit {z : ℂ} (hz : star z * z = 1) : z * star z = 1 := by
  rw [mul_comm]; exact hz

/-- **The middle matrices have orthogonal rows**: `mid_{gg'} mid_{gg'}ᴴ = r · 1`, `r = s · 2^e`. -/
theorem mid_orthogonal (i j : Fin F.h) :
    F.mid i j * (F.mid i j)ᴴ = ((F.s * 2 ^ F.e : ℕ) : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext x x'
  have hA := congrFun (congrFun (F.A_hadamard i j) x.1) x'.1
  have hB := congrFun (congrFun (F.B_hadamard i j) x.2) x'.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hA hB ⊢
  have key : ∀ y : Fin F.s × Cube F.e, F.mid i j x y * star (F.mid i j x' y) =
      (F.γ i j x * star (F.γ i j x')) * ((F.A i j x.1 y.1 * star (F.A i j x'.1 y.1)) *
        (F.B i j x.2 y.2 * star (F.B i j x'.2 y.2))) := by
    intro y
    simp only [mid, star_mul']
    have h1 := mul_star_unit (F.γ_unit j i y)
    calc _ = (F.γ i j x * star (F.γ i j x')) * ((F.A i j x.1 y.1 * star (F.A i j x'.1 y.1)) *
          (F.B i j x.2 y.2 * star (F.B i j x'.2 y.2))) * (F.γ j i y * star (F.γ j i y)) := by ring
      _ = _ := by rw [h1, mul_one]
  simp only [key]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hA, hB]
  by_cases hx : x = x'
  · subst hx
    rw [mul_star_unit (F.γ_unit i j x)]
    simp
  · have : x.1 ≠ x'.1 ∨ x.2 ≠ x'.2 := by
      by_contra h
      push Not at h
      exact hx (Prod.ext h.1 h.2)
    rcases this with h | h <;> simp [h, hx]

end FactorForm

end SymPlGH.Hardness.Ordinary.Chart

namespace SymPlGH.Paper.Coordinates

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 35.3** (residual labels and bits separate). Suppose that the problem is not
`#P`-hard, let `X` be an extremal pump and let the core have unit diagonal. Then there is a factor
form `F` of `X`: for all indices `a = (g, X, k)` and `a' = (g', X', k')`,
`H(a, a') = mid_{gg'}(X, X') U⁰_{gX;g'}(k) U⁰_{g'X';g}(k')`, with
`mid_{gg'}((p, s), (p', s')) = β_{gg'}(p, s) V⁰_{gg'}(p, p') Σ⁰_{gg'}(s, s') β_{g'g}(p', s')`, all
factors of absolute value one; the middle matrices, the matrices `V⁰_{gg'}` and `Σ⁰_{gg'}` and, for
each position `(g, X)`, the matrix `U⁰_{gX}` have orthogonal rows; `mid_{g'g} = mid_{gg'}ᵀ`; one row
of each `U⁰_{gX}` consists of ones; and `Σ⁰_{gg'}` is graded. -/
theorem lemma_35_3 (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) :
    ∃ F : FactorForm P L X,
      (∀ u v, L.core u v = F.mid (F.label u).1 (F.label v).1 ((F.label u).2.1, (F.label u).2.2.1)
          ((F.label v).2.1, (F.label v).2.2.1) *
        F.U (F.label u).1 ((F.label u).2.1, (F.label u).2.2.1) (F.label u).2.2.2 (F.label v).1 *
        F.U (F.label v).1 ((F.label v).2.1, (F.label v).2.2.1) (F.label v).2.2.2 (F.label u).1) ∧
      (∀ i j x y, star (F.mid i j x y) * F.mid i j x y = 1) ∧
      (∀ i j x, star (F.γ i j x) * F.γ i j x = 1) ∧
      (∀ i j p r, star (F.A i j p r) * F.A i j p r = 1) ∧
      (∀ i j x y, star (F.B i j x y) * F.B i j x y = 1) ∧
      (∀ i x a j, star (F.U i x a j) * F.U i x a j = 1) ∧
      (∀ i j, F.mid i j * (F.mid i j)ᴴ = ((F.s * 2 ^ F.e : ℕ) : ℂ) • 1) ∧
      (∀ i j, F.A i j * (F.A i j)ᴴ = (F.s : ℂ) • 1) ∧
      (∀ i j, F.B i j * (F.B i j)ᴴ = ((2 ^ F.e : ℕ) : ℂ) • 1) ∧
      (∀ i x, F.U i x * (F.U i x)ᴴ = (F.h : ℂ) • 1) ∧
      (∀ i j, F.mid j i = (F.mid i j)ᵀ) ∧
      (∀ i x j, F.U i x ⟨0, by have := F.two_le_h; omega⟩ j = 1) ∧
      (∀ i j, IsGraded (F.B i j)) := by
  obtain ⟨F⟩ := factorForm hdiag nh hX
  exact ⟨F, F.factor_mid, F.mid_unit, F.γ_unit, F.A_unit, F.B_unit, F.U_unit, F.mid_orthogonal,
    F.A_hadamard, F.B_hadamard, F.U_hadamard, F.mid_transpose, F.U_row, F.B_graded⟩

end SymPlGH.Paper.Coordinates
