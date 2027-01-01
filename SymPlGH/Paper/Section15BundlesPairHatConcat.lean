module

public import SymPlGH.Paper.Section15BundlesHostPassages
public import SymPlGH.Paper.Section15BundlesPairHatActs

/-!
# Section 15.11, Lemma 15.68: the extension `1 ⊗ f` commutes with the concatenation of strings

For maps of strings `A : 𝒪 ⊗ T₁ → 𝒪 ⊗ T₁'` and `B : 𝒪 ⊗ T₂ → 𝒪 ⊗ T₂'` commuting with the two actions of `𝒪`, the
extension `1 ⊗ –` (`pairHat`) of their product over `𝒪`, `ε' (A ⊗ B) ε^*`, is the product over `𝒪 ⊗ 𝒪` of the
extensions. Both products are read by the tensor rules (`concat_tensor_eq`); the extension commutes with the right
tensor rule entrywise, and with the left tensor rule since the passage of `𝒪 ⊗ 𝒪` past a string is the passage of
the first numbers after that of the second, and the passage of the first numbers cancels against its inverse.

* `pairHat_adjLeft_of_commute`: `1 ⊗ f` commutes with the left action of `𝒪 ⊗ 𝒪` for `f` commuting with the left
  action of `𝒪`;
* `pairHat_rtensorMat`, `pairHat_ltensorMat`: the extension and the tensor rules;
* `pairHat_concat`: the extension commutes with the concatenation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- The entries of `f̂ = 1 ⊗ f` at joins. -/
theorem pairHat_join_apply (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) (z zt x xt : F.Tup σ) (y' : Y') (y : Y) :
    pairHat σ f (F.tupJoin σ σ z zt, y') (F.tupJoin σ σ x xt, y) = if z = x then f (zt, y') (xt, y) else 0 := by
  simp only [pairHat, Matrix.of_apply, F.tupSplit_tupJoin]

/-- **`f̂ = 1 ⊗ f` commutes with the left action of `𝒪 ⊗ 𝒪`**, for a map commuting with the left action of `𝒪`. -/
theorem pairHat_adjLeft_of_commute (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ)
    (hl : ∀ η, f * adjLeft F σ η = adjLeft F σ η * f) (η : F.Tup (CodeFamily.appendSort σ σ) → ℂ) :
    pairHat σ f * adjLeft F (CodeFamily.appendSort σ σ) η =
      adjLeft F (CodeFamily.appendSort σ σ) η * pairHat σ f := by
  -- `f (ξ · –) = ξ · f (–)` entrywise
  have hd : ∀ (A zt xt : F.Tup σ) (y : Y') (y' : Y),
      ∑ k, f (zt, y) (k, y') * F.frameMul σ k (A, xt) = ∑ k, F.frameMul σ zt (A, k) * f (k, y) (xt, y') := by
    intro A zt xt y y'
    have h := congrFun (congrFun (hl (Pi.single A 1)) (zt, y)) (xt, y')
    simp only [adjLeft, listLeft, leftMulM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.of_apply, Matrix.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ite_mul, zero_mul, Finset.sum_ite_eq] at h
    exact h
  refine intertwine_left_of_gen F σ σ _ _ isLeftActionOf_adjLeft isLeftActionOf_adjLeft _ (fun e => ?_)
    (fun ρ => ?_) η
  · ext ⟨p, y⟩ ⟨p', y'⟩
    obtain ⟨⟨z, zt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p
    obtain ⟨⟨x, xt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p'
    simp only [CodeFamily.tupJoinEquiv_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, F.sum_tupJoin σ σ,
      F.sum_tupJoin σ σ]
    simp only [pairHat_join_apply, adjLeft, listLeft, kroneckerMap_apply, F.leftMulM_appendedConst σ σ,
      Matrix.one_apply]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    ring
  · ext ⟨p, y⟩ ⟨p', y'⟩
    obtain ⟨⟨z, zt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p
    obtain ⟨⟨x, xt⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p'
    simp only [CodeFamily.tupJoinEquiv_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, F.sum_tupJoin σ σ,
      F.sum_tupJoin σ σ]
    simp only [pairHat_join_apply, adjLeft_tailVec_join_apply]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    have e1 : ∀ bt A, ∑ k, f (zt, y) (k, y') * (F.tailCross σ σ z x A bt * F.frameMul σ k (A, xt) * ρ bt) =
        ∑ k, F.tailCross σ σ z x A bt * F.frameMul σ zt (A, k) * ρ bt * f (k, y) (xt, y') := by
      intro bt A
      calc _ = F.tailCross σ σ z x A bt * ρ bt * ∑ k, f (zt, y) (k, y') * F.frameMul σ k (A, xt) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [hd A zt xt y y', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bt _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => e1 bt A

/-- `f̂ = 1 ⊗ f` commutes with relabelling the strings. -/
theorem pairHat_submatrix {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) (e' : W' → Y') (e : W → Y) :
    pairHat σ (f.submatrix (Prod.map id e') (Prod.map id e)) =
      (pairHat σ f).submatrix (Prod.map id e') (Prod.map id e) := by
  ext ⟨p, w'⟩ ⟨p', w⟩
  simp only [pairHat, Matrix.of_apply, Matrix.submatrix_apply, Prod.map, id]

/-- `f̂ = 1 ⊗ f` is multiplicative. -/
theorem pairHat_mul_pairHat {Y'' : Type} [Fintype Y''] [DecidableEq Y'']
    (f : Matrix (F.Tup σ × Y'') (F.Tup σ × Y') ℂ) (g : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    pairHat σ (f * g) = pairHat σ f * pairHat σ g := by
  rw [pairHat_eq, pairHat_eq, pairHat_eq, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- **`f̂ = 1 ⊗ f` commutes with the right tensor rule.** -/
theorem pairHat_rtensorMat (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    pairHat σ (rtensorMat f Z) = rtensorMat (pairHat σ f) Z := by
  ext ⟨p, y', z⟩ ⟨p', y, z'⟩
  simp only [pairHat, rtensorMat, Matrix.of_apply]
  split_ifs <;> simp

/-- The left tensor rule, entrywise. -/
theorem ltensorMat_apply_sum {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) (x x' : X) (z z' : Z) (y' : Y') (y : Y) :
    ltensorMat c g (x, (z, y')) (x', (z', y)) =
      ∑ z₁, ∑ x₁, ∑ x₂, star (c (z₁, x₁) (x, z)) * g (x₁, y') (x₂, y) * c (z₁, x₂) (x', z') := by
  simp only [ltensorMat, passInMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_zero, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The passage of `𝒪 ⊗ 𝒪` past a carrier** is the passage of the first numbers after that of the second,
entrywise. -/
theorem framePassage_join_apply {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z) (z₁ z : Z)
    (a₁ a₂ b₁ b₂ : F.Tup σ) :
    F.framePassage P (CodeFamily.appendSort σ σ) (z₁, F.tupJoin σ σ a₁ a₂) (F.tupJoin σ σ b₁ b₂, z) =
      ∑ w, F.framePassage P σ (z₁, a₁) (b₁, w) * F.framePassage P σ (w, a₂) (b₂, z) := by
  change cableBlocks (fun i => P.pass (CodeFamily.appendSort σ σ i)) (F.tupJoin σ σ a₁ a₂) (F.tupJoin σ σ b₁ b₂)
    z₁ z = _
  rw [F.cableBlocks_appendSort (fun r => P.pass r) σ σ, Matrix.mul_apply]
  rfl

/-- Four sums in the order of the last two first. -/
theorem sum_passage_swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **A passage cancels against its inverse** inside a sandwich: the sums over the passed labels of
`(α D)^* G (β E)` collapse when `α^* β` is a multiple of the identity. -/
theorem sum_passage_cancel {Z U W U₂ V₂ : Type} [Fintype Z] [Fintype U] [Fintype W] [DecidableEq W] [Fintype U₂]
    [Fintype V₂] (α β : Z → U → W → ℂ) (D : W → U₂ → ℂ) (G : U₂ → V₂ → ℂ) (E : W → V₂ → ℂ) (κ : ℂ)
    (hu : ∀ w v, ∑ z, ∑ u, star (α z u w) * β z u v = if w = v then κ else 0) :
    ∑ z, ∑ u, ∑ u₂, ∑ v₂, star (∑ w, α z u w * D w u₂) * G u₂ v₂ * ∑ v, β z u v * E v v₂ =
      κ * ∑ w, ∑ u₂, ∑ v₂, star (D w u₂) * G u₂ v₂ * E w v₂ := by
  have step : ∀ u₂ v₂, ∑ z, ∑ u, star (∑ w, α z u w * D w u₂) * G u₂ v₂ * ∑ v, β z u v * E v v₂ =
      ∑ w, κ * (star (D w u₂) * G u₂ v₂ * E w v₂) := by
    intro u₂ v₂
    have e1 : ∑ z, ∑ u, star (∑ w, α z u w * D w u₂) * G u₂ v₂ * ∑ v, β z u v * E v v₂ =
        ∑ v, ∑ w, (∑ z, ∑ u, star (α z u w) * β z u v) * (star (D w u₂) * G u₂ v₂ * E v v₂) := by
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine (sum_passage_swap _).trans ?_
      repeat (refine Finset.sum_congr rfl fun _ _ => ?_)
      ring
    rw [e1]
    simp only [hu, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = ∑ u₂, ∑ v₂, ∑ w, κ * (star (D w u₂) * G u₂ v₂ * E w v₂) := by
        refine (sum_passage_swap _).trans ?_
        exact Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun v₂ _ => step u₂ v₂
    _ = ∑ w, ∑ u₂, ∑ v₂, κ * (star (D w u₂) * G u₂ v₂ * E w v₂) :=
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- **`f̂ = 1 ⊗ f` commutes with the left tensor rule**: the passage of `𝒪 ⊗ 𝒪` past the carrier is the passage of
the first numbers after that of the second, and the first cancels against its inverse. -/
theorem pairHat_ltensorMat {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)
    (g : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    pairHat σ (ltensorMat (F.framePassage P σ) g) =
      ltensorMat (F.framePassage P (CodeFamily.appendSort σ σ)) (pairHat σ g) := by
  have hu := (framePassage_unitary (F := F) (w := σ) P).2
  ext ⟨p, z, y'⟩ ⟨p', z', y⟩
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (F.tupJoinEquiv σ σ).surjective p'
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [pairHat_join_apply, ltensorMat_apply_sum, ltensorMat_apply_sum]
  simp only [F.sum_tupJoin σ σ, pairHat_join_apply, framePassage_join_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hκ : ∀ w v, ∑ z₁, ∑ u, star (F.framePassage P σ (z₁, u) (a₁, w)) * F.framePassage P σ (z₁, u) (b₁, v) =
      if w = v then (if a₁ = b₁ then 1 else 0) else 0 := by
    intro w v
    have e := congrFun (congrFun hu (a₁, w)) (b₁, v)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at e
    rw [e]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : w = v <;> simp [h₁, h₂]
  have key := sum_passage_cancel (fun z₁ u w => F.framePassage P σ (z₁, u) (a₁, w))
    (fun z₁ u v => F.framePassage P σ (z₁, u) (b₁, v)) (fun w u₂ => F.framePassage P σ (w, u₂) (a₂, z))
    (fun u₂ v₂ => g (u₂, y') (v₂, y)) (fun v v₂ => F.framePassage P σ (v, v₂) (b₂, z')) _ hκ
  beta_reduce at key
  rw [key]
  split_ifs <;> simp

end Generic

section Concat

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

/-- **`f̂ = 1 ⊗ f` commutes with the concatenation of strings** (Lemma 15.68): for maps of strings commuting with the
two actions of `𝒪`, the first a map of the carriers of the coarse codes, the extension of their product over `𝒪` is
the product over `𝒪 ⊗ 𝒪` of the extensions. -/
theorem pairHat_concat {T₁ T₁' T₂ T₂' : List Bool}
    (A : Matrix ((shoreFamily M).Tup bundleSort × strType q T₁') ((shoreFamily M).Tup bundleSort × strType q T₁) ℂ)
    (B : Matrix ((shoreFamily M).Tup bundleSort × strType q T₂') ((shoreFamily M).Tup bundleSort × strType q T₂) ℂ)
    (hA : ActsCommute M bundleSort T₁ T₁' A) (hB : ActsCommute M bundleSort T₂ T₂' B)
    (hcA : CodeFamily.Carrier.Hom ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T₁))
      ((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor ((shoreKindCharts M).strCarrier T₁'))
      A) :
    pairHat bundleSort (strConcat (shoreKindCharts M) bundleSort T₁' T₂' * (A ⊗ₖ B) *
        (strConcat (shoreKindCharts M) bundleSort T₁ T₂)ᴴ) =
      strConcat (shoreKindCharts M) bundleSort4 T₁' T₂' * (pairHat bundleSort A ⊗ₖ pairHat bundleSort B) *
        (strConcat (shoreKindCharts M) bundleSort4 T₁ T₂)ᴴ := by
  rw [concat_tensor_eq M bundleSort A B (fun g => (hA (Pi.single g 1)).2) (fun g => (hB (Pi.single g 1)).1),
    concat_tensor_eq M bundleSort4 (pairHat bundleSort A) (pairHat bundleSort B)
      (fun g => pairHat_adjRight bundleSort A hcA (fun η => (hA η).2) _)
      (fun g => pairHat_adjLeft_of_commute bundleSort B (fun η => (hB η).1) _),
    pairHat_submatrix, pairHat_mul_pairHat, pairHat_ltensorMat, pairHat_rtensorMat]

end Concat

end SymPlGH.Paper.Section15Steps
