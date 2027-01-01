module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE

/-!
# Partial trace for the signed tensor reading of a string

On an even coordinate vector the graded tensor formula gives an ordinary
partial trace. In the odd-odd part, the first matrix and its product with
the parity operator both have vanishing trace.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {A B T S S₁ S' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype T] [Fintype S₁] [DecidableEq S₁]

private def closePtrLin (σ : S ≃ S₁ × S') : Matrix S S ℂ →ₗ[ℂ] Matrix S' S' ℂ where
  toFun := ptrLeftOf σ
  map_add' X Y := by ext; simp [ptrLeftOf, Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [ptrLeftOf, Finset.mul_sum]

private def closePtrContract (split : T ≃ A × B) (u : A → ℂ) : (T → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun v j := ∑ i, star (u i) * v (split.symm (i,j))
  map_add' v w := by funext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by funext; simp [Finset.mul_sum, mul_left_comm c]

omit [DecidableEq S₁] in
private theorem closePtr_tensor (σ : S ≃ S₁ × S') (X Y : Matrix S₁ S₁ ℂ) (F G : Matrix S' S' ℂ) :
    closePtrLin σ ((X ⊗ₖ F + Y ⊗ₖ G).submatrix σ σ) =
      Matrix.trace X • F + Matrix.trace Y • G := by
  change ptrLeftOf σ _ = _
  ext i j
  simp [ptrLeftOf, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag,
    Finset.sum_mul, Finset.sum_add_distrib]

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype T] in
private theorem closePtr_contract_tensor (split : T ≃ A × B) (u a : A → ℂ) (b : B → ℂ) :
    closePtrContract split u (fun t => a (split t).1 * b (split t).2) = (star u ⬝ᵥ a) • b := by
  funext j
  change ∑ i, star (u i) * (a (split (split.symm (i,j))).1 * b (split (split.symm (i,j))).2) = _
  simp [dotProduct, Finset.sum_mul, mul_assoc]

private theorem closePtr_col_mem (P : Matrix A A ℂ) (i : A) :
    P.col i ∈ LinearMap.range (Matrix.toLin' P) :=
  ⟨Pi.single i 1, Matrix.mulVec_single_one P i⟩

private theorem closePtr_col (α : A → ZMod 2) (P : Matrix A A ℂ)
    (hP : P * parityOpS α = parityOpS α * P) (i : A) :
    parityOpS α *ᵥ P.col i = ((-1 : ℂ) ^ (α i).val) • P.col i := by
  funext j
  have h := congrArg (fun X : Matrix A A ℂ => X j i) hP.symm
  simpa [parityOpS, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mulVec_diagonal,
    Matrix.col, mul_comm] using h

private theorem closePtr_odd (par₁ : S₁ → ZMod 2) (X : Matrix S₁ S₁ ℂ)
    (h : parityOpS par₁ * X * parityOpS par₁ = -X) :
    Matrix.trace X = 0 ∧ Matrix.trace (X * parityOpS par₁) = 0 := by
  have hd (i : S₁) : X i i = 0 := by
    have h₁ := congrArg (fun M : Matrix S₁ S₁ ℂ => M i i) h
    simp only [parityOpS, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at h₁
    have hi : (-1 : ℂ) ^ (par₁ i).val * (-1 : ℂ) ^ (par₁ i).val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (h₁ - X i i * hi) / 2
  simp [Matrix.trace, Matrix.diag, hd, parityOpS, Matrix.mul_diagonal]

private theorem closePtr_zmod (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

variable (split : T ≃ A × B) (σ : S ≃ S₁ × S')
  (α : A → ZMod 2) (β : B → ZMod 2) (par₁ : S₁ → ZMod 2)
  (P : Matrix A A ℂ) (Q : Matrix B B ℂ)
  (Ξ : (T → ℂ) →ₗ[ℂ] Matrix S S ℂ) (Ξ₁ : (A → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ)
  (Ξ' : (B → ℂ) →ₗ[ℂ] Matrix S' S' ℂ)
  (u : A → ℂ) (v : T → ℂ)
  (hP : P * parityOpS α = parityOpS α * P)
  (hQ : Q * parityOpS β = parityOpS β * Q)
  (hv : (P ⊗ₖ Q).submatrix split split *ᵥ v = v)
  (hpar : ∀ t, α (split t).1 ≠ β (split t).2 → v t = 0)
  (htensor : ∀ a ∈ LinearMap.range (Matrix.toLin' P), ∀ b ∈ LinearMap.range (Matrix.toLin' Q),
    Ξ (fun s => a (split s).1 * b (split s).2) =
      (Ξ₁ a ⊗ₖ Ξ' ((1 / 2 : ℂ) • (b + parityOpS β *ᵥ b)) +
        (Ξ₁ a * parityOpS par₁) ⊗ₖ Ξ' ((1 / 2 : ℂ) • (b - parityOpS β *ᵥ b))).submatrix σ σ)
  (hprefix : ∀ a, Ξ₁ (parityOpS α *ᵥ a) = parityOpS par₁ * Ξ₁ a * parityOpS par₁)

omit [Fintype T] in
include hP hQ htensor hprefix in
private theorem closePtr_column (i : A) (j : B) (hij : α i = β j)
    (htrace : Matrix.trace (Ξ₁ (P.col i)) = star u ⬝ᵥ P.col i) :
    closePtrLin σ (Ξ (fun t => P.col i (split t).1 * Q.col j (split t).2)) =
      Ξ' (closePtrContract split u (fun t => P.col i (split t).1 * Q.col j (split t).2)) := by
  rw [htensor _ (closePtr_col_mem P i) _ (closePtr_col_mem Q j), closePtr_tensor,
    closePtr_contract_tensor, map_smul Ξ' (star u ⬝ᵥ P.col i), ← htrace]
  rcases closePtr_zmod (α i) with hi | hi
  · have hq : parityOpS β *ᵥ Q.col j = Q.col j := by
      rw [closePtr_col β Q hQ, ← hij, hi, ZMod.val_zero, pow_zero, one_smul]
    have hhalf : (1 / 2 : ℂ) • (Q.col j + Q.col j) = Q.col j := by
      funext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hq, hhalf, sub_self, smul_zero, map_zero, smul_zero, add_zero]
  · have hp : parityOpS α *ᵥ P.col i = -P.col i := by
      rw [closePtr_col α P hP, hi, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]
    have ho : parityOpS par₁ * Ξ₁ (P.col i) * parityOpS par₁ = -Ξ₁ (P.col i) := by
      rw [← hprefix, hp, map_neg]
    obtain ⟨h₁,h₂⟩ := closePtr_odd par₁ _ ho
    simp [h₁,h₂]

include hP hQ hv hpar htensor hprefix

private theorem closePtr_core
    (htrace : ∀ i, Matrix.trace (Ξ₁ (P.col i)) = star u ⬝ᵥ P.col i) :
    ptrLeftOf σ (Ξ v) = Ξ' (fun j => ∑ i, star (u i) * v (split.symm (i,j))) := by
  let c (t : T) := fun s : T =>
    P.col (split t).1 (split s).1 * Q.col (split t).2 (split s).2
  have hdecomp : v = ∑ t, v t • c t := by
    refine hv.symm.trans ?_
    funext s
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, Matrix.col]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  change closePtrLin σ (Ξ v) = Ξ' (closePtrContract split u v)
  rw [hdecomp, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : α (split t).1 = β (split t).2
  · simp only [map_smul]
    exact congrArg (v t • ·) (closePtr_column split σ α β par₁ P Q Ξ Ξ₁ Ξ' u hP hQ htensor hprefix _ _ h (htrace _))
  · simp [hpar t h]

/-- Partial trace of a signed reading is contraction against the unit of the prefix. -/
theorem chart_close_ptr
    (htrace : ∀ a ∈ LinearMap.range (Matrix.toLin' P), Matrix.trace (Ξ₁ a) = star u ⬝ᵥ a) :
    ptrLeftOf σ (Ξ v) = Ξ' (fun j => ∑ i, star (u i) * v (split.symm (i,j))) :=
  closePtr_core split σ α β par₁ P Q Ξ Ξ₁ Ξ' u v hP hQ hv hpar htensor hprefix
    fun i => htrace _ (closePtr_col_mem P i)

/-- For an even unit it suffices to identify the trace on even vectors. -/
theorem chart_close_ptr_even
    (hu : parityOpS α *ᵥ u = u)
    (htrace : ∀ a ∈ LinearMap.range (Matrix.toLin' P), parityOpS α *ᵥ a = a →
      star u ⬝ᵥ a = Matrix.trace (Ξ₁ a)) :
    ptrLeftOf σ (Ξ v) = Ξ' (fun j => ∑ i, star (u i) * v (split.symm (i,j))) := by
  refine closePtr_core split σ α β par₁ P Q Ξ Ξ₁ Ξ' u v hP hQ hv hpar htensor hprefix fun i => ?_
  rcases closePtr_zmod (α i) with hi | hi
  · exact (htrace _ (closePtr_col_mem P i) (by
      rw [closePtr_col α P hP, hi, ZMod.val_zero, pow_zero, one_smul])).symm
  · have hp : parityOpS α *ᵥ P.col i = -P.col i := by
      rw [closePtr_col α P hP, hi, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]
    have ho : parityOpS par₁ * Ξ₁ (P.col i) * parityOpS par₁ = -Ξ₁ (P.col i) := by
      rw [← hprefix, hp, map_neg]
    rw [(closePtr_odd par₁ _ ho).1]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases closePtr_zmod (α j) with hj | hj
    · have h := congrFun hp j
      simp only [parityOpS, Matrix.mulVec_diagonal, hj, ZMod.val_zero, pow_zero, one_mul, Pi.neg_apply] at h
      have hz : P.col i j = 0 := by linear_combination h / 2
      rw [hz, mul_zero]
    · have h := congrFun hu j
      simp only [parityOpS, Matrix.mulVec_diagonal, hj, show (1 : ZMod 2).val = 1 from rfl, pow_one] at h
      have hz : u j = 0 := by linear_combination -h / 2
      rw [Pi.star_apply, hz, star_zero, zero_mul]

end SymPlGH.Paper.Section15Steps
