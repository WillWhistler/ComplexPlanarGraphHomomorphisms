module

public import SymPlGH.Paper.Section15StepsLiftsPad
public import SymPlGH.Paper.Section15StepsListFrobenius
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame

/-!
# Section 15.11, Lemma 15.43 (8b): the concatenation on the product over the list algebra

For lists with at least two numbers, the concatenation `ε : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S S'` satisfies
`ε^* ε = ∑ r(yᵢ) ⊗ l(y'ᵢ)`, the projection onto the product over `𝒩` (`strConcat_adjoint_mul`); with
`ε ε^* = 1` (`strConcatTo_coisometry`) this says that `ε` is a unitary from `(𝒩 ⊗ S) ⊗_𝒩 (𝒩 ⊗ S')`
onto `𝒩 ⊗ S S'`. In particular `ε` is injective on the product over `𝒩` (`strConcat_injective_on`).

* `list_coUnit_mul`: `∑_b (m^* 𝟙)(a, b) m(x, (b, y)) = conj m(y, (a, x))`, the coproduct of the unit
  against a product (from the Frobenius law and the unit).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {n : ℕ} (sort : Fin (n + 2) → Bool)

local notation "G" => F.Tup sort

/-- The Frobenius law, mirrored: `∑_b conj m(x, (x', b)) m(y', (b, y)) = ∑_c m(c, (x, y)) conj m(c, (x', y'))`. -/
theorem list_frobenius_mirror (x x' y y' : G) :
    ∑ b, star (F.frameMul sort x (x', b)) * F.frameMul sort y' (b, y) =
      ∑ c, F.frameMul sort c (x, y) * star (F.frameMul sort c (x', y')) := by
  have h := congrArg star (list_frobenius_apply F sort x y x' y')
  simp only [star_sum, star_mul', star_star] at h
  rw [h]

/-- **The coproduct of the unit against a product**: `∑_b (m^* 𝟙)(a, b) m(x, (b, y)) = conj m(y, (a, x))`. -/
theorem list_coUnit_mul (a x y : G) :
    ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * F.frameMul sort x (b, y) =
      star (F.frameMul sort y (a, x)) := by
  have e : ∀ c, ∑ b, star (F.frameMul sort c (a, b)) * F.frameMul sort x (b, y) =
      ∑ d, F.frameMul sort d (c, y) * star (F.frameMul sort d (a, x)) := fun c =>
    list_frobenius_mirror sort c a y x
  simp only [coUnit, CodeFamily.frameUnit, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The entries of the product over `𝒩` of two strings with lists adjoined. -/
theorem balanceWith_strings_apply (S S' : List Bool) (η θ η' θ' : G) (s t : strType q S) (s' t' : strType q S') :
    balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft F sort) ((η, s), (η', s')) ((θ, t), (θ', t')) =
      (if s' = t' then 1 else 0) * ∑ σ, F.frameMul sort η (θ, σ) *
        ∑ τ, star (F.framePassage (K.strCarrier S) sort (t, τ) (σ, s)) * star (F.frameMul sort θ' (τ, η')) := by
  have hc : ∀ τ, ∑ p2, coUnit (F.frameMul sort) (F.frameUnit sort) (τ, p2) * F.frameMul sort η' (p2, θ') =
      star (F.frameMul sort θ' (τ, η')) := fun τ => list_coUnit_mul sort τ η' θ'
  simp only [balanceWith, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    adjRight, adjLeft, listLeft, SymPlGH.Evaluation.Odd.Structure.rightActM,
    SymPlGH.Evaluation.Odd.Structure.leftMulM, Matrix.of_apply, Matrix.one_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Fintype.sum_prod_type]
  by_cases hs : s' = t'
  · simp only [hs, if_true, one_mul, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, p1]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← hc τ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  · simp [hs]

/-- The first of four sums moved innermost. -/
theorem sum_first_innermost {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ b, ∑ c, ∑ d, ∑ a, g a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The entries of `ε^* ε` for the concatenation of two strings with lists adjoined. -/
theorem strConcat_adjoint_mul_apply (S S' : List Bool) (η θ η' θ' : G) (s t : strType q S)
    (s' t' : strType q S') :
    ((strConcat K sort S S')ᴴ * strConcat K sort S S') ((η, s), (η', s')) ((θ, t), (θ', t')) =
      (if s' = t' then 1 else 0) * ∑ σ, F.frameMul sort η (θ, σ) *
        ∑ τ, star (F.framePassage (K.strCarrier S) sort (t, τ) (σ, s)) * star (F.frameMul sort θ' (τ, η')) := by
  have reidx : ∀ g : G × strType q (S ++ S') → ℂ, ∑ z, g z =
      ∑ η₀, ∑ a₁ : strType q S, ∑ a₂ : strType q S', g (η₀, (strAppendEquiv S S').symm (a₁, a₂)) := by
    intro g
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η₀ _ => ?_
    rw [← (strAppendEquiv S S').symm.sum_comp, Fintype.sum_prod_type]
  rw [Matrix.mul_apply, reidx]
  simp only [Matrix.conjTranspose_apply, strConcatTo, Matrix.of_apply, Equiv.cast_refl, Equiv.refl_apply,
    Equiv.apply_symm_apply, star_sum, star_mul', apply_ite star, star_one, star_zero, star_star,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hs : s' = t'
  swap
  · have hs' : ¬ t' = s' := fun h => hs h.symm
    simp [hs, hs']
  subst hs
  simp only [if_true, one_mul]
  set P := F.framePassage (K.strCarrier S) sort with hP
  set m := F.frameMul sort with hm
  -- the Frobenius law, the product law, and the unitarity of the passage
  have frob : ∀ ζ ζ', ∑ η₀, star (m η₀ (η, ζ)) * m η₀ (θ, ζ') = ∑ b, m η (θ, b) * star (m ζ' (b, ζ)) :=
    fun ζ ζ' => (list_frobenius_apply F sort η ζ θ ζ').symm
  have law : ∀ b ζ (a₁ : strType q S), ∑ ζ', star (P (t, θ') (ζ', a₁)) * star (m ζ' (b, ζ)) =
      ∑ y₁, ∑ σ, ∑ τ, star (P (y₁, σ) (ζ, a₁)) * star (P (t, τ) (b, y₁)) * star (m θ' (τ, σ)) := by
    intro b ζ a₁
    have h := congrArg star (SymPlGH.Evaluation.Odd.Codes.FrameChain.framePassage_productLaw F sort (K.strCarrier S) t θ' b ζ a₁)
    simpa only [star_sum, star_mul'] using h
  have uni : ∀ (y₁ : strType q S) (σ : G), ∑ a₁ : strType q S, ∑ ζ, P (s, η') (ζ, a₁) * star (P (y₁, σ) (ζ, a₁)) =
      if s = y₁ ∧ η' = σ then 1 else 0 := by
    intro y₁ σ
    have hu := (CodeFamily.cablePass_unitary (fun i => (K.strCarrier S).pass (sort i))
      fun i => (K.strCarrier S).magic _).1
    have := congrFun (congrFun hu (s, η')) (y₁, σ)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
    simp only [Matrix.conjTranspose_apply, Prod.mk.injEq] at this
    rw [Finset.sum_comm]
    exact this
  simp only [Complex.star_def] at frob law uni ⊢
  calc ∑ η₀, ∑ a₁, (∑ ζ, (starRingEnd ℂ) (m η₀ (η, ζ)) * P (s, η') (ζ, a₁)) *
        ∑ ζ', m η₀ (θ, ζ') * (starRingEnd ℂ) (P (t, θ') (ζ', a₁))
      = ∑ a₁, ∑ ζ, ∑ ζ', (∑ η₀, (starRingEnd ℂ) (m η₀ (η, ζ)) * m η₀ (θ, ζ')) *
          (P (s, η') (ζ, a₁) * (starRingEnd ℂ) (P (t, θ') (ζ', a₁))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        simp only [Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ζ' _ => Finset.sum_congr rfl fun η₀ _ => by ring
    _ = ∑ a₁, ∑ ζ, ∑ ζ', (∑ b, m η (θ, b) * (starRingEnd ℂ) (m ζ' (b, ζ))) *
          (P (s, η') (ζ, a₁) * (starRingEnd ℂ) (P (t, θ') (ζ', a₁))) := by simp only [frob]
    _ = ∑ b, m η (θ, b) * ∑ a₁, ∑ ζ, P (s, η') (ζ, a₁) *
          ∑ ζ', (starRingEnd ℂ) (P (t, θ') (ζ', a₁)) * (starRingEnd ℂ) (m ζ' (b, ζ)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [sum_first_innermost]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun ζ _ =>
          Finset.sum_congr rfl fun ζ' _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, m η (θ, b) * ∑ a₁, ∑ ζ, P (s, η') (ζ, a₁) *
          ∑ y₁, ∑ σ, ∑ τ, (starRingEnd ℂ) (P (y₁, σ) (ζ, a₁)) * (starRingEnd ℂ) (P (t, τ) (b, y₁)) *
            (starRingEnd ℂ) (m θ' (τ, σ)) := by simp only [law]
    _ = ∑ b, m η (θ, b) * ∑ y₁, ∑ σ, ∑ τ,
          (∑ a₁, ∑ ζ, P (s, η') (ζ, a₁) * (starRingEnd ℂ) (P (y₁, σ) (ζ, a₁))) *
            ((starRingEnd ℂ) (P (t, τ) (b, y₁)) * (starRingEnd ℂ) (m θ' (τ, σ))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, a₁]; rw [sum_first_innermost]
        conv_lhs => rw [sum_first_innermost]
        exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun a₁ _ =>
            Finset.sum_congr rfl fun ζ _ => by ring
    _ = ∑ σ, m η (θ, σ) * ∑ τ, (starRingEnd ℂ) (P (t, τ) (σ, s)) * (starRingEnd ℂ) (m θ' (τ, η')) := by
        simp only [uni, ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **`ε^* ε` is the projection onto the product over `𝒩`**: `ε^* ε = ∑ r(yᵢ) ⊗ l(y'ᵢ)`. -/
theorem strConcat_adjoint_mul (S S' : List Bool) :
    (strConcat K sort S S')ᴴ * strConcat K sort S S' =
      balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft F sort) := by
  ext ⟨⟨η, s⟩, ⟨η', s'⟩⟩ ⟨⟨θ, t⟩, ⟨θ', t'⟩⟩
  rw [strConcat_adjoint_mul_apply, balanceWith_strings_apply]

/-- **The concatenation is injective on the product over `𝒩`**: a vector of `(𝒩 ⊗ S) ⊗_𝒩 (𝒩 ⊗ S')`
that the concatenation kills is zero. -/
theorem strConcat_injective_on (S S' : List Bool)
    {v : (G × strType q S) × (G × strType q S') → ℂ}
    (hv : balanceWith sort (adjRight F sort (K.strCarrier S)) (adjLeft F sort) *ᵥ v = v)
    (h0 : strConcat K sort S S' *ᵥ v = 0) : v = 0 := by
  rw [← hv, ← strConcat_adjoint_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

end SymPlGH.Paper.Section15Steps
