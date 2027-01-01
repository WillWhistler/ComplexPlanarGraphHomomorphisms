module

public import SymPlGH.Paper.Section15StepsBundlesLiftTau

/-!
# Section 15.11, Lemma 15.56 (vi): the passages over the longer lists beside the identity of `ℛ`

The comparison maps of the proof of Lemma 15.56, (vi), for the passage of an object through a string `U` of legs
over `𝒩' = 𝒩 ⊗ ℛ`, whose wire over `𝒩'` is read through `Γ_U : 𝒩' ⊗ U → (𝒩 ⊗ U) ⊗ ℛ`:

* `longPassFurther`: `ℛ ⊗ (𝒩' ⊗ U) → (𝒩 ⊗ U) ⊗ ℛ`, the further list of the object carried past `𝒩 ⊗ U` (by the passage
  `Φ_U`) and multiplied with the further list of the string: the balancing over `𝒩'` of the source of a passage;
* `longPassOut`: `(𝒩' ⊗ U) ⊗ (V ⊗ ℛ) → ((𝒩 ⊗ U) ⊗ V) ⊗ ℛ`, the further list of the string carried past the object
  `V` (by a passage `Ψ` of `ℛ` through `V`) and multiplied with its further list: the balancing of the target.

A passage `R'` over `𝒩'` is *`R` beside the identity of `ℛ`* when `longPassOut Ψ R' = (R ⊗ 1)(1 ⊗ longPassFurther)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Forms

variable {U U' V R : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R]

/-- **The source comparison** `ℛ ⊗ U' → U ⊗ ℛ` (for `U' = 𝒩' ⊗ T`, `U = 𝒩 ⊗ T`): the string is read through `Γ`
as `u₁ ⊗ r₁`, the further list `ρ` of the object passes `u₁` by `Φ` (becoming `b`) and is multiplied with `r₁`. -/
def longPassFurther (Γ : Matrix (U × R) U' ℂ) (Φ : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix (U × R) (R × U') ℂ :=
  Matrix.of fun p q => ∑ u₁, ∑ r₁, ∑ b, Γ (u₁, r₁) q.2 * Φ (p.1, b) (q.1, u₁) * m p.2 (b, r₁)

/-- **The target comparison** `U' ⊗ (V ⊗ ℛ) → (U ⊗ V) ⊗ ℛ`: the string is read through `Γ` as `u ⊗ ρ`, the further
list `ρ` of the string passes the object `V` by `Ψ` (becoming `b`) and is multiplied with the further list `r'` of the
object. -/
def longPassOut (Γ : Matrix (U × R) U' ℂ) (Ψ : Matrix (V × R) (R × V) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix ((U × V) × R) (U' × (V × R)) ℂ :=
  Matrix.of fun p q => ∑ ρ, ∑ b, Γ (p.1.1, ρ) q.1 * Ψ (p.1.2, b) (ρ, q.2.1) * m p.2 (b, q.2.2)

/-- The source comparison beside the object: `(V ⊗ ℛ) ⊗ U' → (V ⊗ U) ⊗ ℛ`. -/
def longPassIn (Γ : Matrix (U × R) U' ℂ) (Φ : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ) :
    Matrix ((V × U) × R) ((V × R) × U') ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then longPassFurther Γ Φ m (p.1.2, p.2) (q.1.2, q.2) else 0

end Forms

section Compress

variable {U U' W W' L R : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype W]
  [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The target comparison through the compressed passage. -/
theorem longPassOut_compress (Γ : Matrix (U × R) U' ℂ) (Ψ : Matrix (W × R) (R × W) ℂ) (m : Matrix R (R × R) ℂ)
    (i : Matrix W L ℂ) (hi : iᴴ * i = 1)
    (hc : ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = Ψ * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ))) :
    longPassOut Γ (compressThrough Ψ i) m * ((1 : Matrix U' U' ℂ) ⊗ₖ (i ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (((1 : Matrix U U ℂ) ⊗ₖ iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * longPassOut Γ Ψ m := by
  -- `(i^* ⊗ 1) Ψ = τ (1 ⊗ i^*)`
  have hk : (iᴴ ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = compressThrough Ψ i * ((1 : Matrix R R ℂ) ⊗ₖ iᴴ) := by
    rw [compressThrough, Matrix.mul_assoc _ ((1 : Matrix R R ℂ) ⊗ₖ i), ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc, hi, Matrix.one_mul,
      Matrix.mul_one]
  ext ⟨⟨u, l⟩, r⟩ ⟨u', ⟨w, r'⟩⟩
  have hke : ∀ (b ρ : R), ∑ w₀, star (i w₀ l) * Ψ (w₀, b) (ρ, w) =
      ∑ l₀, compressThrough Ψ i (l, b) (ρ, l₀) * star (i w l₀) := by
    intro b ρ
    have e := congrFun (congrFun hk (l, b)) (ρ, w)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    exact e
  simp only [longPassOut, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_one, star_zero]
  calc ∑ l₀, (∑ ρ, ∑ b, Γ (u, ρ) u' * compressThrough Ψ i (l, b) (ρ, l₀) * m r (b, r')) * star (i w l₀)
      = ∑ ρ, ∑ b, Γ (u, ρ) u' * (∑ l₀, compressThrough Ψ i (l, b) (ρ, l₀) * star (i w l₀)) * m r (b, r') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [tauSum3a]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ ρ, ∑ b, Γ (u, ρ) u' * (∑ w₀, star (i w₀ l) * Ψ (w₀, b) (ρ, w)) * m r (b, r') := by simp only [hke]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [tauSum3a]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The source comparison beside the compressed object. -/
theorem longPassIn_compress (Γ : Matrix (U × R) U' ℂ) (Φ : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ)
    (i : Matrix W L ℂ) :
    longPassIn (V := W) Γ Φ m * ((i ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (1 : Matrix U' U' ℂ)) =
      ((i ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix R R ℂ)) * longPassIn (V := L) Γ Φ m := by
  ext ⟨⟨w, u⟩, r⟩ ⟨⟨l, ρ⟩, u'⟩
  simp only [longPassIn, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **A passage over the longer lists given by compression is the compressed passage beside the identity of `ℛ`**:
if the passage `R̃'` over `𝒩'`, read through `J`, is `R̃` beside the identity of `ℛ` on the range of `Π = i i^*`, then
its compression by `i' = J (i ⊗ 1)` is the compression of `R̃` by `i` beside the identity of `ℛ`, the further list
carried through the lift by `τ`. -/
theorem longPass_compress (Γ : Matrix (U × R) U' ℂ) (Φ : Matrix (U × R) (R × U) ℂ) (m : Matrix R (R × R) ℂ)
    (Ψ : Matrix (W × R) (R × W) ℂ) (i : Matrix W L ℂ) (hi : iᴴ * i = 1)
    (hc : ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * Ψ = Ψ * ((1 : Matrix R R ℂ) ⊗ₖ (i * iᴴ)))
    (J : Matrix W' (W × R) ℂ) (Rt : Matrix (U × W) (W × U) ℂ) (Rt' : Matrix (U' × W') (W' × U') ℂ)
    (hcore : longPassOut Γ Ψ m * ((1 : Matrix U' U' ℂ) ⊗ₖ Jᴴ) * Rt' * (J ⊗ₖ (1 : Matrix U' U' ℂ)) *
        (((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (1 : Matrix U' U' ℂ)) =
      (Rt ⊗ₖ (1 : Matrix R R ℂ)) * longPassIn Γ Φ m * (((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (1 : Matrix U' U' ℂ))) :
    longPassOut Γ (compressThrough Ψ i) m * (((1 : Matrix U' U' ℂ) ⊗ₖ (J * (i ⊗ₖ (1 : Matrix R R ℂ)))ᴴ) * Rt' *
        ((J * (i ⊗ₖ (1 : Matrix R R ℂ))) ⊗ₖ (1 : Matrix U' U' ℂ))) =
      ((((1 : Matrix U U ℂ) ⊗ₖ iᴴ) * Rt * (i ⊗ₖ (1 : Matrix U U ℂ))) ⊗ₖ (1 : Matrix R R ℂ)) * longPassIn Γ Φ m := by
  set I1 := i ⊗ₖ (1 : Matrix R R ℂ) with hI1
  set Q := ((i * iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (1 : Matrix U' U' ℂ) with hQ
  have hQI : Q * (I1 ⊗ₖ (1 : Matrix U' U' ℂ)) = I1 ⊗ₖ (1 : Matrix U' U' ℂ) := by
    rw [hQ, hI1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc, hi, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_one]
  have e1 : (1 : Matrix U' U' ℂ) ⊗ₖ (J * I1)ᴴ = ((1 : Matrix U' U' ℂ) ⊗ₖ I1ᴴ) * ((1 : Matrix U' U' ℂ) ⊗ₖ Jᴴ) := by
    rw [conjTranspose_mul, ← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (J * I1) ⊗ₖ (1 : Matrix U' U' ℂ) = (J ⊗ₖ (1 : Matrix U' U' ℂ)) * (I1 ⊗ₖ (1 : Matrix U' U' ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hout := longPassOut_compress Γ Ψ m i hi hc
  have hin := longPassIn_compress (W := W) (L := L) Γ Φ m i
  rw [e1, e2]
  calc longPassOut Γ (compressThrough Ψ i) m * (((1 : Matrix U' U' ℂ) ⊗ₖ I1ᴴ) * ((1 : Matrix U' U' ℂ) ⊗ₖ Jᴴ) * Rt' *
        ((J ⊗ₖ (1 : Matrix U' U' ℂ)) * (I1 ⊗ₖ (1 : Matrix U' U' ℂ))))
      = (longPassOut Γ (compressThrough Ψ i) m * ((1 : Matrix U' U' ℂ) ⊗ₖ I1ᴴ)) *
          (((1 : Matrix U' U' ℂ) ⊗ₖ Jᴴ) * Rt' * (J ⊗ₖ (1 : Matrix U' U' ℂ)) * (Q * (I1 ⊗ₖ (1 : Matrix U' U' ℂ)))) := by
        rw [hQI]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix U U ℂ) ⊗ₖ iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) *
          (longPassOut Γ Ψ m * ((1 : Matrix U' U' ℂ) ⊗ₖ Jᴴ) * Rt' * (J ⊗ₖ (1 : Matrix U' U' ℂ)) * Q) *
          (I1 ⊗ₖ (1 : Matrix U' U' ℂ)) := by
        rw [hout]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix U U ℂ) ⊗ₖ iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * (Rt ⊗ₖ (1 : Matrix R R ℂ)) *
          (longPassIn Γ Φ m * (Q * (I1 ⊗ₖ (1 : Matrix U' U' ℂ)))) := by
        rw [hcore]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix U U ℂ) ⊗ₖ iᴴ) ⊗ₖ (1 : Matrix R R ℂ)) * (Rt ⊗ₖ (1 : Matrix R R ℂ)) *
          (((i ⊗ₖ (1 : Matrix U U ℂ)) ⊗ₖ (1 : Matrix R R ℂ)) * longPassIn (V := L) Γ Φ m) := by
        rw [hQI, hI1, hin]
    _ = _ := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

end Compress

end SymPlGH.Paper.Section15Steps
