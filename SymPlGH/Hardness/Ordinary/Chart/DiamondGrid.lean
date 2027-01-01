module

public import SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra

/-!
# The diamond in the coordinates of the factor form

Lemma 35.4 and its proof: in
`Δ(R(z))((i, j, a), (i', j', a'))` the inner colours `(k, l, b)`,
`(k, l', b')` lie in one `F`-class; by the expression of the diamond of a class
projection as a sum over the classes, the hidden factors of the outer colours cancel
against their conjugates, and the sums over `b` and `b'` give
`h [i = i']` each, by the orthogonality of the columns of `u_{kl}` and
`u_{kl'}`.

`diamond_grid`: for a matrix `X` on the grid that is supported on the
`F`-classes, `X((k,r,y,b),(k',r',y',b')) = [k = k', r = r'] f_{k,r}(y, y')`,
the diamond of `X` at outer colours `(i,p,x,a)`, `(i',p',x',a')` is `0` for
`i ≠ i'` and, for `i = i'`,
`|A|² Σ_{k,r,y,y'} f_{k,r}(y,y') w(y) conj w(y')`, `w(y) = G_ki(y,x) conj G_ki(y,x')`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra

open scoped BigOperators
open Classical

variable {O S M A : Type} [Fintype O] [Fintype S] [Fintype M] [Fintype A]
  [DecidableEq O] [DecidableEq S] [DecidableEq M] [DecidableEq A]
variable {H : (O × S × M × A) → (O × S × M × A) → ℂ} (hH : GridHadamard H)
  (p₀ : S) (x₀ : M) (a₀ : A)

/-- A matrix on the grid supported on the `F`-classes. -/
def onF (f : O → S → M → M → ℂ) (c d : O × S × M × A) : ℂ :=
  if c.1 = d.1 ∧ c.2.1 = d.2.1 then f c.1 c.2.1 c.2.2.1 d.2.2.1 else 0

omit [DecidableEq M] [DecidableEq A] in
/-- The sum over the grid of a matrix supported on the `F`-classes. -/
theorem sum_onF (f : O → S → M → M → ℂ) (g : (O × S × M × A) → (O × S × M × A) → ℂ) :
    ∑ c, ∑ d, onF f c d * g c d =
      ∑ k, ∑ r, ∑ y, ∑ b, ∑ y', ∑ b', f k r y y' * g (k, r, y, b) (k, r, y', b') := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single r]
    · simp [onF]
    · intro r' _ hr; simp [onF, Ne.symm hr]
    · simp
  · intro k' _ hk; simp [onF, Ne.symm hk]
  · simp

include hH x₀

/-- **The diamond in grid coordinates.** -/
theorem diamond_grid (hS : 0 < Fintype.card S) (hM : 0 < Fintype.card M)
    (hA : 0 < Fintype.card A) (eAO : A ≃ O) (f : O → S → M → M → ℂ)
    (i : O) (p : S) (x : M) (a : A) (i' : O) (p' : S) (x' : M) (a' : A) :
    ∑ c, ∑ d, onF f c d * (H c (i, p, x, a) * star (H d (i, p, x, a)) *
        star (H c (i', p', x', a') * star (H d (i', p', x', a')))) =
      if i = i' then (Fintype.card A : ℂ) ^ 2 * ∑ k, ∑ r, ∑ y, ∑ y', f k r y y' *
        ((Gm H p₀ a₀ k i y x * star (Gm H p₀ a₀ k i y x')) *
          star (Gm H p₀ a₀ k i y' x * star (Gm H p₀ a₀ k i y' x'))) else 0 := by
  rw [sum_onF]
  have fF : ∀ k r y b (j : O) (q : S) (z : M) (c : A), H (k, r, y, b) (j, q, z, c) =
      γ H p₀ x₀ a₀ k j r y * V H p₀ x₀ a₀ k j r q * Gm H p₀ a₀ k j y z *
        γ H p₀ x₀ a₀ j k q z * U H p₀ x₀ a₀ k r y j b * U H p₀ x₀ a₀ j q z k c :=
    fun k r y b j q z c => factor_form hH p₀ x₀ a₀ k r y b j q z c
  simp only [fF]
  split_ifs with hii
  · subst hii
    have term : ∀ k r y b y' b', f k r y y' *
        (γ H p₀ x₀ a₀ k i r y * V H p₀ x₀ a₀ k i r p * Gm H p₀ a₀ k i y x * γ H p₀ x₀ a₀ i k p x *
            U H p₀ x₀ a₀ k r y i b * U H p₀ x₀ a₀ i p x k a *
          star (γ H p₀ x₀ a₀ k i r y' * V H p₀ x₀ a₀ k i r p * Gm H p₀ a₀ k i y' x *
            γ H p₀ x₀ a₀ i k p x * U H p₀ x₀ a₀ k r y' i b' * U H p₀ x₀ a₀ i p x k a) *
          star (γ H p₀ x₀ a₀ k i r y * V H p₀ x₀ a₀ k i r p' * Gm H p₀ a₀ k i y x' *
              γ H p₀ x₀ a₀ i k p' x' * U H p₀ x₀ a₀ k r y i b * U H p₀ x₀ a₀ i p' x' k a' *
            star (γ H p₀ x₀ a₀ k i r y' * V H p₀ x₀ a₀ k i r p' * Gm H p₀ a₀ k i y' x' *
              γ H p₀ x₀ a₀ i k p' x' * U H p₀ x₀ a₀ k r y' i b' * U H p₀ x₀ a₀ i p' x' k a'))) =
        f k r y y' * ((Gm H p₀ a₀ k i y x * star (Gm H p₀ a₀ k i y x')) *
          star (Gm H p₀ a₀ k i y' x * star (Gm H p₀ a₀ k i y' x'))) := by
      intro k r y b y' b'
      have g1 := γ_unit hH p₀ x₀ a₀ k i r y
      have g2 := γ_unit hH p₀ x₀ a₀ k i r y'
      have g3 := γ_unit hH p₀ x₀ a₀ i k p x
      have g4 := γ_unit hH p₀ x₀ a₀ i k p' x'
      have v1 := V_unit hH p₀ x₀ a₀ k i r p
      have v2 := V_unit hH p₀ x₀ a₀ k i r p'
      have u1 := U_unit hH p₀ x₀ a₀ k r y i b
      have u2 := U_unit hH p₀ x₀ a₀ k r y' i b'
      have u3 := U_unit hH p₀ x₀ a₀ i p x k a
      have u4 := U_unit hH p₀ x₀ a₀ i p' x' k a'
      simp only [star_mul, star_star]
      calc _ = f k r y y' * ((Gm H p₀ a₀ k i y x * star (Gm H p₀ a₀ k i y x')) *
            (star (Gm H p₀ a₀ k i y' x) * Gm H p₀ a₀ k i y' x')) *
          ((star (γ H p₀ x₀ a₀ k i r y) * γ H p₀ x₀ a₀ k i r y) *
            (star (γ H p₀ x₀ a₀ k i r y') * γ H p₀ x₀ a₀ k i r y') *
            (star (γ H p₀ x₀ a₀ i k p x) * γ H p₀ x₀ a₀ i k p x) *
            (star (γ H p₀ x₀ a₀ i k p' x') * γ H p₀ x₀ a₀ i k p' x') *
            (star (V H p₀ x₀ a₀ k i r p) * V H p₀ x₀ a₀ k i r p) *
            (star (V H p₀ x₀ a₀ k i r p') * V H p₀ x₀ a₀ k i r p') *
            (star (U H p₀ x₀ a₀ k r y i b) * U H p₀ x₀ a₀ k r y i b) *
            (star (U H p₀ x₀ a₀ k r y' i b') * U H p₀ x₀ a₀ k r y' i b') *
            (star (U H p₀ x₀ a₀ i p x k a) * U H p₀ x₀ a₀ i p x k a) *
            (star (U H p₀ x₀ a₀ i p' x' k a') * U H p₀ x₀ a₀ i p' x' k a')) := by ring
        _ = _ := by rw [g1, g2, g3, g4, v1, v2, u1, u2, u3, u4]; ring
    simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  · -- the hidden sum at `b` vanishes
    have hcol : ∀ k r y, ∑ b, U H p₀ x₀ a₀ k r y i b * star (U H p₀ x₀ a₀ k r y i' b) = 0 := by
      intro k r y
      have := u_cols hH p₀ x₀ a₀ hS hM hA eAO k r y i i'
      rw [ite_eq_right_iff.mpr (fun h => absurd h hii)] at this
      have h2 := congrArg star this
      rw [star_sum, star_zero] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun b _ => by rw [star_mul, star_star, mul_comm]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp only [star_mul, star_star]
    calc _ = ∑ b, (f k r y y' * (γ H p₀ x₀ a₀ k i r y * V H p₀ x₀ a₀ k i r p * Gm H p₀ a₀ k i y x *
            γ H p₀ x₀ a₀ i k p x * U H p₀ x₀ a₀ i p x k a *
          (star (U H p₀ x₀ a₀ i p x k a) * star (U H p₀ x₀ a₀ k r y' i b') *
            star (γ H p₀ x₀ a₀ i k p x) * star (Gm H p₀ a₀ k i y' x) *
            star (V H p₀ x₀ a₀ k i r p) * star (γ H p₀ x₀ a₀ k i r y')) *
          (γ H p₀ x₀ a₀ k i' r y' * V H p₀ x₀ a₀ k i' r p' * Gm H p₀ a₀ k i' y' x' *
              γ H p₀ x₀ a₀ i' k p' x' * U H p₀ x₀ a₀ k r y' i' b' * U H p₀ x₀ a₀ i' p' x' k a' *
            (star (U H p₀ x₀ a₀ i' p' x' k a') *
              star (γ H p₀ x₀ a₀ i' k p' x') * star (Gm H p₀ a₀ k i' y x') *
              star (V H p₀ x₀ a₀ k i' r p') * star (γ H p₀ x₀ a₀ k i' r y))))) *
          (U H p₀ x₀ a₀ k r y i b * star (U H p₀ x₀ a₀ k r y i' b)) :=
          Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [← Finset.mul_sum, hcol, mul_zero]

end SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra
