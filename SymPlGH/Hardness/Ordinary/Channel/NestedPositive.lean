module

public import SymPlGH.Hardness.Ordinary.Channel.NestedBlocks

/-!
# Positivity of the even unary of the odd path

Section 32: the even unary `∑_y |v_z(y)|²` of the odd
path `Hᴴ L Lᴴ H`, `L = H ∘ T`, is positive since `T_b` has positive
diagonal. In the form used for Lemma 32.7 with definite blocks
(`nestedUnary_pos`): if `X ⊆ D(X)` and `T` is symmetric, vanishes off `X`
and is positive definite on every `X`-block, then the unary is positive at
every colour.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Definiteness on a block forces injectivity on complex vectors of the block. -/
theorem toC_mulVec_ne_zero {X : Setoid ι} {T : Matrix ι ι ℝ} {y₀ : ι}
    (posdef : ∀ v : ι → ℝ, (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v))
    {w : ι → ℂ} (hw : OnClass X y₀ w) (hne : w ≠ 0) : toC T *ᵥ w ≠ 0 := by
  intro h0
  have re : T *ᵥ (fun y => (w y).re) = 0 := funext fun i => by
    have := congrArg Complex.re (congrFun h0 i)
    simpa [toC, Matrix.mulVec, dotProduct, Complex.re_sum] using this
  have im : T *ᵥ (fun y => (w y).im) = 0 := funext fun i => by
    have := congrArg Complex.im (congrFun h0 i)
    simpa [toC, Matrix.mulVec, dotProduct, Complex.im_sum] using this
  have z : ∀ (v : ι → ℝ), (∀ y, ¬ X.r y₀ y → v y = 0) → T *ᵥ v = 0 → v = 0 := by
    intro v hv hTv
    by_contra hv0
    have := posdef v hv hv0
    rw [hTv, dotProduct_zero] at this
    exact lt_irrefl _ this
  have r0 := z _ (fun y hy => by simp [hw y hy]) re
  have i0 := z _ (fun y hy => by simp [hw y hy]) im
  exact hne (funext fun y => Complex.ext (congrFun r0 y) (congrFun i0 y))

/-- **The even unary of the odd path is positive** at definite blocks. -/
theorem nestedUnary_pos {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    {X : Setoid ι} (incl : X ≤ hadamardColumnDual H hH X) {T : Matrix ι ι ℝ} (hT : T.IsSymm)
    (off : ∀ y y', ¬ X.r y y' → T y y' = 0)
    (posdef : ∀ y₀ (v : ι → ℝ), (∀ y, ¬ X.r y₀ y → v y = 0) → v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v))
    (z : ι) : 0 < nestedUnary H T z := by
  set y₀ := z
  set w := toC T *ᵥ frameVec H X y₀ z
  have une : frameVec H X y₀ z ≠ 0 := by
    intro h
    have := congrFun h y₀
    simp only [frameVec, X.refl y₀, ite_true, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · have := ratio_unit hH y₀ y₀ y₀; rw [star_eq_zero.mp h1, star_zero, zero_mul] at this
      exact zero_ne_one this
    · have := unit_mul_star hH y₀ z; rw [h1, zero_mul] at this; exact zero_ne_one this
  have wne : w ≠ 0 := toC_mulVec_ne_zero (posdef y₀) (frameVec_onClass H X y₀ z) une
  have entry := nestedEntry_eq hH hsym incl hT off y₀ z z
  have gpos : 0 < (gramOf (fun z => toC T *ᵥ frameVec H X y₀ z) z z).re := by
    have : gramOf (fun z => toC T *ᵥ frameVec H X y₀ z) z z ≠ 0 :=
      fun h => wne (dotProduct_star_self_eq_zero.mp h)
    have nn : 0 ≤ gramOf (fun z => toC T *ᵥ frameVec H X y₀ z) z z := dotProduct_star_self_nonneg _
    exact (Complex.lt_def.mp (lt_of_le_of_ne nn (Ne.symm this))).1
  rw [← entry, nestedEntry_self_re] at gpos
  refine lt_of_lt_of_le gpos (Finset.sum_le_sum fun y _ => ?_)
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

end SymPlGH.Hardness.Ordinary.Channel
