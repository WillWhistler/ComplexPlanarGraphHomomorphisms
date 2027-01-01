module

public import SymPlGH.Paper.Section14SmallestGadgetTable
public import SymPlGH.Paper.Section14Examples

/-!
# The gadgets realise the channel of the weight of Step 5

For the smallest instance of Section 14, Step 5 of the proof of Lemma 14.13 with
`a = 3`, `b = 1` and the weight `f(k) = i^{k²}` gives the matrices

  `V_y(x, z) = (1/4) Σ_k f(k) C³(x, k) C̄(z, k) C̄³(x, y) C(z, y)`   (`stepFiveV`),

`V_y = T` for even `y` and `V_y = T'` for odd `y`, with the matrices `T = W₀/2`, `T' = W₁/2`
printed in the paragraph "The smallest instance with a table" (`stepFiveV_eq_printed`). The tables of
the native gadgets `channelOperator` and `channelOperatorStar` are `64` times the matrices of the
channel `Φ(Y) = (1/4) Σ_y V_y Y V_y^*` and of its adjoint `Φ^*(Y) = (1/4) Σ_y V_y^* Y V_y`
(`table_channelOperator_family`, `table_channelOperatorStar_family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights SymPlGH.Paper.OrderEight
open scoped ComplexConjugate

/-- **The matrices of the weight** (Step 5 of the proof of Lemma 14.13, `a = 3`, `b = 1`,
`n = 4`, the weight `i^{k²}`): `V_y(x, z) = (1/4) Σ_k f(k) C³(x, k) C̄(z, k) C̄³(x, y) C(z, y)`. -/
def stepFiveV (y x z : ZMod 4) : ℂ :=
  (1 / 4) * ∑ k : ZMod 4,
    EvenWeights.phase k k * EvenWeights.phase x k ^ 3 * star (EvenWeights.phase z k) *
      star (EvenWeights.phase x y ^ 3) * EvenWeights.phase z y

/-- Four times the matrices of the weight, in the Gaussian integers. -/
def stepFiveVZ (y x z : ZMod 4) : GaussianInt :=
  ∑ k : ZMod 4, ipZ (k * k) * ipZ (x * k) ^ 3 * star (ipZ (z * k)) * star (ipZ (x * y) ^ 3) * ipZ (z * y)

theorem phase_eq_ipZ (u v : ZMod 4) : EvenWeights.phase u v = ((ipZ (u * v) : GaussianInt) : ℂ) := by
  unfold EvenWeights.phase ipZ
  rw [map_pow, GaussianInt.toComplex_def']
  simp

theorem star_toComplex (w : GaussianInt) : star (w : ℂ) = ((star w : GaussianInt) : ℂ) := by
  rw [GaussianInt.toComplex_star, Complex.star_def]

theorem stepFiveV_eq (y x z : ZMod 4) : stepFiveV y x z = (1 / 4) * ((stepFiveVZ y x z : GaussianInt) : ℂ) := by
  unfold stepFiveV stepFiveVZ
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [phase_eq_ipZ, ← map_pow, star_toComplex, map_mul]

theorem stepFiveVZ_closed :
    ∀ y x z : ZMod 4, stepFiveVZ y x z = gaussSumOne (x + z) * ipZ ((x + z) * y) := by
  decide

/-- **The matrices of the weight are the printed `T` and `T'`**: `V_y = T = W₀/2` for even `y` and
`V_y = T' = W₁/2` for odd `y`. -/
theorem stepFiveV_eq_printed (y x z : ZMod 4) :
    stepFiveV y x z = (((if y.val % 2 = 0 then W₀ else W₁) x z : GaussianInt) : ℂ) / 2 := by
  have key : ∀ y x z : ZMod 4, stepFiveVZ y x z = 2 * (if y.val % 2 = 0 then W₀ else W₁) x z := by
    decide
  rw [stepFiveV_eq, key, map_mul]
  simp only [map_ofNat]
  ring

theorem family_closed : ∀ s t : ZMod 4,
    ∑ y : ZMod 4, (gaussSumOne s * ipZ (s * y)) * star (gaussSumOne t * ipZ (t * y)) =
      ((32 * phiInd s t : ℕ) : GaussianInt) := by
  decide

theorem familyStar_closed : ∀ s t : ZMod 4,
    ∑ y : ZMod 4, star (gaussSumOne s * ipZ (s * y)) * (gaussSumOne t * ipZ (t * y)) =
      ((32 * phiInd s t : ℕ) : GaussianInt) := by
  decide

/-- **The gadget realises the channel of the weight**: its table at the output `(a, b)` and the
input `(c, d)` is `64 Φ((a,b),(c,d))`, `Φ((a,b),(c,d)) = (1/4) Σ_y V_y(a, c) V̄_y(b, d)`. -/
theorem table_channelOperator_family (side : Bool) (a b c d : ZMod 4) :
    evenWeightsEmbed ((channelOperator side).table ![sideColour side a, sideColour side b]
        ![sideColour side c, sideColour side d]) =
      64 * ((1 / 4) * ∑ y : ZMod 4, stepFiveV y a c * star (stepFiveV y b d)) := by
  have hc : ∀ n : ℕ, evenWeightsEmbed (n : GaussianRat) = n := fun n => map_natCast evenWeightsEmbed n
  rw [table_channelOperator, hc]
  have h := congrArg (fun w : GaussianInt => (w : ℂ)) (family_closed (a + c) (b + d))
  simp only [map_sum, map_mul, map_natCast, ← star_toComplex] at h
  simp only [stepFiveV_eq, stepFiveVZ_closed, map_mul, star_mul', star_div₀, star_one, star_ofNat]
  rw [← h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul']
  ring

/-- **The gadget realises the adjoint channel**: its table at the output `(a, b)` and the input
`(c, d)` is `64 Φ^*((a,b),(c,d))`, `Φ^*((a,b),(c,d)) = (1/4) Σ_y V̄_y(c, a) V_y(d, b)`. -/
theorem table_channelOperatorStar_family (side : Bool) (a b c d : ZMod 4) :
    evenWeightsEmbed ((channelOperatorStar side).table ![sideColour side a, sideColour side b]
        ![sideColour side c, sideColour side d]) =
      64 * ((1 / 4) * ∑ y : ZMod 4, star (stepFiveV y c a) * stepFiveV y d b) := by
  have hc : ∀ n : ℕ, evenWeightsEmbed (n : GaussianRat) = n := fun n => map_natCast evenWeightsEmbed n
  rw [table_channelOperatorStar, hc]
  have h := congrArg (fun w : GaussianInt => (w : ℂ)) (familyStar_closed (c + a) (d + b))
  simp only [map_sum, map_mul, map_natCast, ← star_toComplex] at h
  rw [add_comm c a, add_comm d b] at h
  simp only [stepFiveV_eq, stepFiveVZ_closed, map_mul, star_mul', star_div₀, star_one, star_ofNat]
  rw [add_comm c a, add_comm d b, ← h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul']
  ring

end SymPlGH.Paper.Examples14
