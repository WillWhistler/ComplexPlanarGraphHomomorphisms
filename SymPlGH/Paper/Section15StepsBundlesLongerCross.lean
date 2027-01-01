module

public import SymPlGH.Paper.Section15StepsBundlesLongerPassagesRealised

/-!
# Section 15.11, Lemma 15.56 (vi): the passage of one lift through another over the longer lists

For the list algebra `𝒩' = 𝒩 ⊗ ℛ`, a lift `X` whose passages over `𝒩'` are its passages over `𝒩` beside the identity
of `ℛ`, and a lift `Y` with the realisation `ρ'_Y = Γ^* (ρ_Y ⊗ 1)` over `𝒩'`, where `ρ_Y` carries the passage `τ_Y` of
`ℛ` through `Y` to its passage through `𝒩 ⊗ T_Y`: the passage `c'_{X,Y} = ν⁻¹ (ρ'^*_Y ⊗ 1) R'_{X,T_Y} (1 ⊗ ρ'_Y)` is
`c_{X,Y}` beside the identity of `ℛ`, the further list of `Y` carried through `X` by `τ_X` at the end:
`longPassOut 1 τ_X m · c'_{X,Y} = (c_{X,Y} ⊗ 1) · longPassIn 1 τ_Y m`.

* `longPassOut_one_mul`, `longPassOut_kron_left`, `longPassIn_one_realised`: the comparison maps read through maps of
  their factors;
* `liftCross_beside`: the passage of one lift through another beside `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A U U₀ U' V W L R : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Fintype U₀]
  [DecidableEq U₀] [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The target comparison through `Γ` is the target comparison without `Γ`, after `Γ`. -/
theorem longPassOut_one_mul (Γ : Matrix (U × R) U' ℂ) (Ψ : Matrix (V × R) (R × V) ℂ) (m : Matrix R (R × R) ℂ) :
    longPassOut (1 : Matrix (U × R) (U × R) ℂ) Ψ m * (Γ ⊗ₖ (1 : Matrix (V × R) (V × R) ℂ)) = longPassOut Γ Ψ m := by
  ext ⟨⟨u, v⟩, r⟩ ⟨u', ⟨v', r'⟩⟩
  simp only [longPassOut, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ₀ _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The target comparison through `(B ⊗ 1) Γ` is `B` beside the target comparison through `Γ`. -/
theorem longPassOut_kron_left (B : Matrix U₀ U ℂ) (Γ : Matrix (U × R) U' ℂ) (Ψ : Matrix (V × R) (R × V) ℂ)
    (m : Matrix R (R × R) ℂ) :
    longPassOut ((B ⊗ₖ (1 : Matrix R R ℂ)) * Γ) Ψ m =
      ((B ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix R R ℂ)) * longPassOut Γ Ψ m := by
  ext ⟨⟨u, v⟩, r⟩ ⟨u', ⟨v', r'⟩⟩
  simp only [longPassOut, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [tauSum3a]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The source comparison read through a realisation**: if `ρ` carries `τ` to `Φ`, then
`longPassIn 1 Φ m (1 ⊗ (ρ ⊗ 1)) = ((1 ⊗ ρ) ⊗ 1) longPassIn 1 τ m`. -/
theorem longPassIn_one_realised (Φ : Matrix (A × R) (R × A) ℂ) (m : Matrix R (R × R) ℂ) (ρ : Matrix A L ℂ)
    (τ : Matrix (L × R) (R × L) ℂ)
    (h : (ρ ⊗ₖ (1 : Matrix R R ℂ)) * τ = Φ * ((1 : Matrix R R ℂ) ⊗ₖ ρ)) :
    longPassIn (V := W) (1 : Matrix (A × R) (A × R) ℂ) Φ m *
        ((1 : Matrix (W × R) (W × R) ℂ) ⊗ₖ (ρ ⊗ₖ (1 : Matrix R R ℂ))) =
      (((1 : Matrix W W ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix R R ℂ)) * longPassIn (V := W) (1 : Matrix (L × R) (L × R) ℂ) τ m := by
  have he : ∀ (a₀ : A) (b ρ₀ : R) (l : L),
      ∑ u, Φ (a₀, b) (ρ₀, u) * ρ u l = ∑ l', ρ a₀ l' * τ (l', b) (ρ₀, l) := by
    intro a₀ b ρ₀ l
    have e := congrFun (congrFun h (a₀, b)) (ρ₀, l)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at e
    exact e.symm
  ext ⟨⟨w, a₀⟩, r₀⟩ ⟨⟨w', ρ₀⟩, ⟨l, r⟩⟩
  simp only [longPassIn, longPassFurther, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with hw
  · calc ∑ u, (∑ b, Φ (a₀, b) (ρ₀, u) * m r₀ (b, r)) * ρ u l
        = ∑ b, (∑ u, Φ (a₀, b) (ρ₀, u) * ρ u l) * m r₀ (b, r) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ b, (∑ l', ρ a₀ l' * τ (l', b) (ρ₀, l)) * m r₀ (b, r) := by simp only [he]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rfl

end Generic

section Strings

variable {l r : ℕ} {Pr : Presentation l r} {R₀ : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R₀ F q) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The passage of one lift through another, over the longer lists** (Lemma 15.56, (vi)): if the passage `R'` of
the first lift through `S = T_Y` over `𝒩'` is `R` beside the identity of `ℛ`, and `ρ` carries the passage `τ_Y` of `ℛ`
through the second lift to its passage through `𝒩 ⊗ S`, then the passage read through `ρ' = Γ_S^* (ρ ⊗ 1)` is the
passage read through `ρ` beside the identity of `ℛ`, the further list of the second lift carried through the first by
`τ_X` at the end. -/
theorem liftCross_beside {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (S : List Bool) (ρ : Matrix (F.Tup s × strType q S) L₂ ℂ) (ν : ℝ)
    (τ₂ : Matrix (L₂ × F.Tup t) (F.Tup t × L₂) ℂ)
    (hint : (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * τ₂ =
      longPhi F s t (K.strCarrier S) * ((1 : Matrix (F.Tup t) (F.Tup t) ℂ) ⊗ₖ ρ))
    (τ₁ : Matrix (L₁ × F.Tup t) (F.Tup t × L₁) ℂ)
    (RS : Matrix ((F.Tup s × strType q S) × L₁) (L₁ × (F.Tup s × strType q S)) ℂ)
    (RS' : Matrix ((F.Tup (CodeFamily.appendSort t s) × strType q S) × (L₁ × F.Tup t))
      ((L₁ × F.Tup t) × (F.Tup (CodeFamily.appendSort t s) × strType q S)) ℂ)
    (hpass : longPassOut (longOut F s t (K.strCarrier S)) τ₁ (F.frameMul t) * RS' =
      (RS ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (longOut F s t (K.strCarrier S)) (longPhi F s t (K.strCarrier S)) (F.frameMul t)) :
    longPassOut (1 : Matrix (L₂ × F.Tup t) (L₂ × F.Tup t) ℂ) τ₁ (F.frameMul t) *
        (((ν : ℂ)⁻¹) • ((((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))ᴴ ⊗ₖ
            (1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ)) * RS' *
          ((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ
            ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))))) =
      ((((ν : ℂ)⁻¹) • ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * RS * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ρ))) ⊗ₖ
          (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
        longPassIn (V := L₁) (1 : Matrix (L₂ × F.Tup t) (L₂ × F.Tup t) ℂ) τ₂ (F.frameMul t) := by
  have uS := longOut_unitary F s t (K.strCarrier S)
  rw [Matrix.mul_smul, smul_kronecker, Matrix.smul_mul]
  congr 1
  have e1 : (((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))ᴴ ⊗ₖ
      (1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ)) =
      ((ρᴴ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * longOut F s t (K.strCarrier S)) ⊗ₖ
        (1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  calc _ = (longPassOut (1 : Matrix (L₂ × F.Tup t) (L₂ × F.Tup t) ℂ) τ₁ (F.frameMul t) *
          (((ρᴴ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * longOut F s t (K.strCarrier S)) ⊗ₖ
            (1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ))) * RS' *
          ((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ
            ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (longPassOut (longOut F s t (K.strCarrier S)) τ₁ (F.frameMul t) * RS') *
          ((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ
            ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) := by
        rw [longPassOut_one_mul, longPassOut_kron_left]; simp only [Matrix.mul_assoc]
    _ = ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (RS ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (longPassIn (V := L₁) (1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ)
            (longPhi F s t (K.strCarrier S)) (F.frameMul t) *
            (((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ longOut F s t (K.strCarrier S)) *
              ((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ
                ((longOut F s t (K.strCarrier S))ᴴ * (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))))) := by
        rw [hpass, longPassIn_eq_one]; simp only [Matrix.mul_assoc]
    _ = ((ρᴴ ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (RS ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) *
          (longPassIn (V := L₁) (1 : Matrix ((F.Tup s × strType q S) × F.Tup t) ((F.Tup s × strType q S) × F.Tup t) ℂ)
            (longPhi F s t (K.strCarrier S)) (F.frameMul t) *
            ((1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) ⊗ₖ (ρ ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)))) := by
        rw [← mul_kronecker_mul (1 : Matrix (L₁ × F.Tup t) (L₁ × F.Tup t) ℂ) 1, Matrix.one_mul,
          ← Matrix.mul_assoc (longOut F s t (K.strCarrier S)), uS.1,
          Matrix.one_mul]
    _ = _ := by
        rw [longPassIn_one_realised _ _ ρ τ₂ hint]
        simp only [← Matrix.mul_assoc]
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

end Strings

end SymPlGH.Paper.Section15Steps
