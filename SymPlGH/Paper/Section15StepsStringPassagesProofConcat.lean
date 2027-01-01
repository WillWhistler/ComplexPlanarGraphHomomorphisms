module

public import SymPlGH.Paper.Section15StepsStringPassagesProofHerm
public import SymPlGH.Paper.Section15StepsLiftsPadBalanced

/-!
# Section 15.11, Lemma 15.38 (7g): the concatenation of a wire with lists and any second wire

For a wire `X` passed by the coarse label wires (a carrier `P`) and any wire `Y`, the concatenation
`(𝒩 ⊗ X) ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ X ⊗ Y` carries the list of the second factor past `X` and multiplies the lists
(`concatGen`, the map `listConcat` of the gluing, Lemma 15.38). It is a coisometry, and its Gram matrix is
the projection onto the product over the list algebra.

* `concatGen_coisometry`: `ε ε^* = 1`.
* `concatGen_adjoint_mul`: `ε^* ε = ∑ r(yᵢ) ⊗ l(y'ᵢ)` (lists of at least two numbers).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coiso

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X)

local notation "G" => F.Tup sort

/-- **The concatenation of `𝒩 ⊗ X` and `𝒩 ⊗ Y`**: the list of the second factor passes `X` to the left
and the lists multiply. -/
def concatGen : Matrix (G × (X × Y)) ((G × X) × (G × Y)) ℂ :=
  Matrix.of fun z w => ∑ ζ, F.frameMul sort z.1 (w.1.1, ζ) *
    (F.framePassage Pc sort)ᴴ (ζ, z.2.1) (w.1.2, w.2.1) * (if z.2.2 = w.2.2 then 1 else 0)

/-- **The concatenation is a coisometry**, `ε ε^* = 1`. -/
theorem concatGen_coisometry : concatGen sort Pc (Y := Y) * (concatGen sort Pc (Y := Y))ᴴ = 1 := by
  set P := F.framePassage Pc sort with hPdef
  have hP : Pᴴ * P = 1 :=
    (CodeFamily.cablePass_unitary (fun i => Pc.pass (sort i)) fun i => Pc.magic _).2
  let B : Matrix (G × (G × (X × Y))) ((G × X) × (G × Y)) ℂ :=
    Matrix.of fun p r => (if p.1 = r.1.1 then 1 else 0) * Pᴴ (p.2.1, p.2.2.1) (r.1.2, r.2.1) *
      (if p.2.2.2 = r.2.2 then 1 else 0)
  let A : Matrix (G × (X × Y)) (G × (G × (X × Y))) ℂ :=
    Matrix.of fun p r => F.frameMul sort p.1 (r.1, r.2.1) * (if p.2 = r.2.2 then 1 else 0)
  have hAB : concatGen sort Pc (Y := Y) = A * B := by
    ext ⟨η₀, y⟩ ⟨⟨η, s⟩, ⟨η', s'⟩⟩
    simp only [concatGen, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, A, B,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simp only [Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rfl
  have si : ∀ (c : Prop) [Decidable c] (x : ℂ), star (if c then x else 0) = if c then star x else 0 := by
    intro c _ x; split_ifs <;> simp
  have hB : B * Bᴴ = 1 := by
    ext ⟨η, ζ, y₁, y₂⟩ ⟨η₁, ζ₁, z₁, z₂⟩
    have k := congrFun (congrFun (show Pᴴ * (Pᴴ)ᴴ = 1 by rw [conjTranspose_conjTranspose, hP])
      (ζ, y₁)) (ζ₁, z₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, B, Matrix.of_apply,
      star_mul', si, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at k ⊢
    simp only [Matrix.one_apply, Prod.mk.injEq] at k ⊢
    by_cases a1 : η = η₁ <;> by_cases a2 : y₂ = z₂ <;> simp_all
  have hA : A * Aᴴ = 1 := by
    have hm := listMul_coisometry F sort
    ext ⟨η₀, y⟩ ⟨η₀', y'⟩
    have k := congrFun (congrFun hm η₀) η₀'
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, A, Matrix.of_apply,
      star_mul', si, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Matrix.conjTranspose_apply] at k ⊢
    rw [k]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases a1 : η₀ = η₀' <;> by_cases a2 : y = y' <;> simp [a1, a2]
  rw [hAB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

end Coiso

section Gram

variable {F : CodeFamily Bool} {n : ℕ} (sort : Fin (n + 2) → Bool) {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (Pc : F.Carrier X)

local notation "G" => F.Tup sort

theorem balanceWith_gen_apply (η θ η' θ' : G) (s t : X) (s' t' : Y) :
    balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) ((η, s), (η', s')) ((θ, t), (θ', t')) =
      (if s' = t' then 1 else 0) * ∑ σ, F.frameMul sort η (θ, σ) *
        ∑ τ, star (F.framePassage Pc sort (t, τ) (σ, s)) * star (F.frameMul sort θ' (τ, η')) := by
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

theorem concatGen_adjoint_mul_apply (η θ η' θ' : G) (s t : X)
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
    fun ζ ζ' => (list_frobenius_apply F sort η ζ θ ζ').symm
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

/-- **`ε^* ε` is the projection onto the product over `𝒩`**: `ε^* ε = ∑ r(yᵢ) ⊗ l(y'ᵢ)`. -/
theorem concatGen_adjoint_mul :
    (concatGen sort Pc (Y := Y))ᴴ * concatGen sort Pc (Y := Y) =
      balanceWith sort (adjRight F sort Pc) (adjLeft (Y := Y) F sort) := by
  ext ⟨⟨η, s⟩, ⟨η', s'⟩⟩ ⟨⟨θ, t⟩, ⟨θ', t'⟩⟩
  rw [concatGen_adjoint_mul_apply, balanceWith_gen_apply]

end Gram

namespace Corner

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

/-- The concatenation of the gluing map is `concatGen`. -/
theorem listConcat_eq_concatGen {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (outerCodeFamily _ _ M.hL M.hR).Carrier X) :
    listConcat M k Pc (Y := Y) = concatGen (listR k) Pc := rfl

end Corner

end SymPlGH.Paper.Section15Steps
