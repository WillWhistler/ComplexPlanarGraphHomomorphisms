module

public import SymPlGH.Paper.Section15StepsStringPassagesProofConcat

/-!
# Section 15.11, Lemma 15.38 (7g): the Gram matrix of the concatenation for lists of any length

The Gram matrix `ε^* ε` of the concatenation is the product over the list algebra whenever the list
algebra satisfies the Frobenius law and the coproduct law of its unit (`concatGen_adjoint_mul_of`). For lists
of at least two numbers these are `list_frobenius_apply` and `list_coUnit_mul`; for lists of one number the
list algebra is the algebra of functions on the classes (`frameMul_oneNumber`), for which both laws hold directly.

* `FrobeniusLaw`, `CoUnitLaw`: the two laws in coordinates.
* `frameMul_oneNumber`, `frobeniusLaw_one`, `coUnitLaw_one`: the lists of one number.
* `concatGen_adjoint_mul_one`: `ε^* ε` is the product over `𝒩` for lists of one number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Laws

variable (F : CodeFamily Bool) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The Frobenius law of the list algebra in coordinates.** -/
def FrobeniusLaw : Prop :=
  ∀ x' y' x y : G, ∑ b, F.frameMul sort x' (x, b) * star (F.frameMul sort y (b, y')) =
    ∑ c, star (F.frameMul sort c (x', y')) * F.frameMul sort c (x, y)

/-- **The coproduct of the unit against a product.** -/
def CoUnitLaw : Prop :=
  ∀ a x y : G, ∑ b, coUnit (F.frameMul sort) (F.frameUnit sort) (a, b) * F.frameMul sort x (b, y) =
    star (F.frameMul sort y (a, x))

end Laws

section Gram

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X)

local notation "G" => F.Tup sort

theorem balanceWith_gen_apply_of (coU : CoUnitLaw F sort) (η θ η' θ' : G) (s t : X) (s' t' : Y) :
    balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) ((η, s), (η', s')) ((θ, t), (θ', t')) =
      (if s' = t' then 1 else 0) * ∑ σ, F.frameMul sort η (θ, σ) *
        ∑ τ, star (F.framePassage Pc sort (t, τ) (σ, s)) * star (F.frameMul sort θ' (τ, η')) := by
  have hc : ∀ τ, ∑ p2, coUnit (F.frameMul sort) (F.frameUnit sort) (τ, p2) * F.frameMul sort η' (p2, θ') =
      star (F.frameMul sort θ' (τ, η')) := fun τ => coU τ η' θ'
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

theorem concatGen_adjoint_mul_apply_of (frob : FrobeniusLaw F sort) (η θ η' θ' : G) (s t : X)
    (s' t' : Y) :
    ((concatGen sort Pc (Y := Y))ᴴ * concatGen sort Pc (Y := Y)) ((η, s), (η', s')) ((θ, t), (θ', t')) =
      (if s' = t' then 1 else 0) * ∑ σ, F.frameMul sort η (θ, σ) *
        ∑ τ, star (F.framePassage Pc sort (t, τ) (σ, s)) * star (F.frameMul sort θ' (τ, η')) := by
  have reidx : ∀ g : G × (X × Y) → ℂ, ∑ z, g z = ∑ η₀, ∑ a₁ : X, ∑ a₂ : Y, g (η₀, (a₁, a₂)) := by
    intro g
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun η₀ _ => Fintype.sum_prod_type _
  rw [Matrix.mul_apply, reidx]
  simp only [Matrix.conjTranspose_apply, concatGen, Matrix.of_apply, star_sum, star_mul', apply_ite star, star_one, star_zero, star_star,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hs : s' = t'
  swap
  · have hs' : ¬ t' = s' := fun h => hs h.symm
    simp [hs, hs']
  subst hs
  simp only [if_true, one_mul]
  set P := F.framePassage Pc sort with hP
  set m := F.frameMul sort with hm
  -- the Frobenius law, the product law, and the unitarity of the passage
  have frob : ∀ ζ ζ', ∑ η₀, star (m η₀ (η, ζ)) * m η₀ (θ, ζ') = ∑ b, m η (θ, b) * star (m ζ' (b, ζ)) :=
    fun ζ ζ' => (frob η ζ θ ζ').symm
  have law : ∀ b ζ (a₁ : X), ∑ ζ', star (P (t, θ') (ζ', a₁)) * star (m ζ' (b, ζ)) =
      ∑ y₁, ∑ σ, ∑ τ, star (P (y₁, σ) (ζ, a₁)) * star (P (t, τ) (b, y₁)) * star (m θ' (τ, σ)) := by
    intro b ζ a₁
    have h := congrArg star (SymPlGH.Evaluation.Odd.Codes.FrameChain.framePassage_productLaw F sort Pc t θ' b ζ a₁)
    simpa only [star_sum, star_mul'] using h
  have uni : ∀ (y₁ : X) (σ : G), ∑ a₁ : X, ∑ ζ, P (s, η') (ζ, a₁) * star (P (y₁, σ) (ζ, a₁)) =
      if s = y₁ ∧ η' = σ then 1 else 0 := by
    intro y₁ σ
    have hu := (CodeFamily.cablePass_unitary (fun i => Pc.pass (sort i))
      fun i => Pc.magic _).1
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

/-- **`ε^* ε` is the projection onto the product over `𝒩`**, given the two laws. -/
theorem concatGen_adjoint_mul_of (frob : FrobeniusLaw F sort) (coU : CoUnitLaw F sort) :
    (concatGen sort Pc (Y := Y))ᴴ * concatGen sort Pc (Y := Y) =
      balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) := by
  ext ⟨⟨η, s⟩, ⟨η', s'⟩⟩ ⟨⟨θ, t⟩, ⟨θ', t'⟩⟩
  rw [concatGen_adjoint_mul_apply_of sort Pc frob, balanceWith_gen_apply_of sort Pc coU]

end Gram

section One

variable {F : CodeFamily Bool} (sort : Fin 1 → Bool)

/-- **The list algebra of one number is the algebra of functions on the classes**: `m(z, (x, y)) = [x = z][y = z]`. -/
theorem frameMul_oneNumber (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = (if x 0 = z 0 then 1 else 0) * (if y 0 = z 0 then 1 else 0) := by
  rw [CodeFamily.frameMul_succ]
  simp only [CodeFamily.headCross, SymPlGH.Evaluation.Odd.Opened.cableBlocks, List.ofFn_zero, List.prod_nil,
    CodeFamily.frameMul_zero, mul_one, Matrix.one_apply]
  have hc : Fintype.card (F.Tup (fun i : Fin 0 => sort i.succ)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨fun i => i.elim0, fun a => funext fun i => i.elim0⟩
  rw [Finset.sum_const, Finset.card_univ, hc, one_smul]
  by_cases h1 : x 0 = z 0 <;> by_cases h2 : y 0 = z 0 <;> simp [h1, h2] <;> aesop

/-- Sums over the lists of one number are sums over the classes at the number. -/
theorem sum_tup_one {M : Type} [AddCommMonoid M] (f : F.Tup sort → M) :
    ∑ z, f z = ∑ c : F.X (sort 0), f (Fin.cons c (fun i : Fin 0 => i.elim0)) := by
  rw [CodeFamily.sum_tup_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  haveI : Unique (F.Tup (fun i : Fin 0 => sort i.succ)) :=
    ⟨⟨fun i => i.elim0⟩, fun a => funext fun i => i.elim0⟩
  rw [Fintype.sum_unique]
  congr 2
  exact funext fun i => i.elim0

theorem frobeniusLaw_one : FrobeniusLaw F sort := by
  intro x' y' x y
  simp only [frameMul_oneNumber, apply_ite star, star_one, star_zero, star_mul', mul_ite, ite_mul, one_mul, mul_one,
    zero_mul, mul_zero]
  rw [sum_tup_one, sum_tup_one]
  by_cases h1 : x 0 = x' 0 <;> by_cases h2 : y' 0 = y 0 <;> by_cases h3 : x' 0 = y 0 <;>
    simp [h1, h2, h3, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> aesop

theorem coUnitLaw_one : CoUnitLaw F sort := by
  intro a x y
  simp only [coUnit, CodeFamily.frameUnit, mul_one, frameMul_oneNumber, apply_ite star, star_one, star_zero,
    star_mul', mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
  rw [sum_tup_one]
  simp only [sum_tup_one]
  by_cases h1 : a 0 = x 0 <;> by_cases h2 : y 0 = x 0 <;> by_cases h3 : a 0 = y 0 <;>
    simp [h1, h2, h3, Finset.sum_ite_eq', Finset.sum_ite_eq] <;> aesop

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X)

/-- **`ε^* ε` is the projection onto the product over `𝒩`, for lists of one number.** -/
theorem concatGen_adjoint_mul_one :
    (concatGen sort Pc (Y := Y))ᴴ * concatGen sort Pc (Y := Y) =
      balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) :=
  concatGen_adjoint_mul_of sort Pc (frobeniusLaw_one sort) (coUnitLaw_one sort)

end One

end SymPlGH.Paper.Section15Steps
