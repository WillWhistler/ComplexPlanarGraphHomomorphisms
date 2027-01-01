module

public import SymPlGH.Evaluation.Odd.Chains.BimRegular
public import SymPlGH.Evaluation.Odd.Chains.BimTensor

/-!
# The unit and the action maps

Section 43: the action `K X → X` is unitary, since in this basis its adjoint sends `x` to `∑ b_i ⊗ b_i x` by
the star test and `∑ b_i² = 1`, and likewise on the right. The left action `Λ_M : K ⊗ M → M`,
`b_i ⊗ m ↦ b_i m`, has `Λ Λ^* = 1` and `Λ^* Λ` the balancing projection of `K ⊗ M` (`actL_mul_adj`,
`actL_adj_mul`), it intertwines the actions and is natural in `M`.
Compressed to the balanced product it is the left unitor (`BimCat.leftUnitorHom`); the right
action gives the right unitor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- **The unit**: the reference as a bimodule over itself. -/
abbrev unitObj (F : RefFrobenius K) : BimCat F := ⟨F.regular⟩

/-- The left action map `K ⊗ M → M` in coordinates. -/
def actL (M : BimCat F) : Matrix M.bim.ι (Fin F.k × M.bim.ι) ℂ :=
  Matrix.of fun m p => M.bim.left (F.b p.1) m p.2

/-- The right action map `M ⊗ K → M` in coordinates. -/
def actR (M : BimCat F) : Matrix M.bim.ι (M.bim.ι × Fin F.k) ℂ :=
  Matrix.of fun m p => M.bim.right (op (F.b p.2)) m p.1

/-- The left action of a basis element of the reference is self-adjoint. -/
theorem left_b_adj (M : BimCat F) (i : Fin F.k) : (M.bim.left (F.b i))ᴴ = M.bim.left (F.b i) := by
  rw [← M.bim.left_star, F.sa]

/-- The right action of a basis element of the reference is self-adjoint. -/
theorem right_b_adj (M : BimCat F) (i : Fin F.k) :
    (M.bim.right (op (F.b i)))ᴴ = M.bim.right (op (F.b i)) := by
  rw [← M.bim.right_star, F.sa]

/-- The left action map `K ⊗ M → M` is a coisometry. -/
theorem actL_mul_adj (M : BimCat F) : actL M * (actL M)ᴴ = 1 := by
  have h : ∀ m n, (actL M * (actL M)ᴴ) m n = (∑ i, M.bim.left (F.b i) * (M.bim.left (F.b i))ᴴ) m n := by
    intro m n
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    rfl
  ext m n
  rw [h]
  simp only [left_b_adj, ← map_mul, ← map_sum, F.sum_sq, map_one]

/-- The right action map `M ⊗ K → M` is a coisometry. -/
theorem actR_mul_adj (M : BimCat F) : actR M * (actR M)ᴴ = 1 := by
  have h : ∀ m n, (actR M * (actR M)ᴴ) m n =
      (∑ i, M.bim.right (op (F.b i)) * (M.bim.right (op (F.b i)))ᴴ) m n := by
    intro m n
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    rfl
  ext m n
  rw [h]
  have hs : ∑ i, M.bim.right (op (F.b i)) * M.bim.right (op (F.b i)) = 1 := by
    simp only [← map_mul, ← op_mul, ← map_sum, ← Finset.op_sum, F.sum_sq, op_one, map_one]
  simp only [right_b_adj, hs]

/-- The left action of a combination of basis elements. -/
theorem left_expand (M : BimCat F) (x : K) :
    M.bim.left x = ∑ l, F.τ (F.b l * x) • M.bim.left (F.b l) := by
  conv_lhs => rw [← F.expand x]
  rw [map_sum]
  simp only [map_smul]

/-- The right action of `x` expands in the right actions of the orthonormal basis. -/
theorem right_expand (M : BimCat F) (x : K) :
    M.bim.right (op x) = ∑ l, F.τ (F.b l * x) • M.bim.right (op (F.b l)) := by
  conv_lhs => rw [← F.expand x]
  rw [Finset.op_sum, map_sum]
  simp only [MulOpposite.op_smul, map_smul]

/-- The range projection of the adjoint left action map is the balancing projection of `K ⊗ M`. -/
theorem actL_adj_mul (M : BimCat F) :
    (actL M)ᴴ * actL M = F.regular.balancing M.bim F.toSeparability := by
  ext ⟨i, m⟩ ⟨j, m'⟩
  have e1 : ((actL M)ᴴ * actL M) (i, m) (j, m') = M.bim.left (F.b i * F.b j) m m' := by
    rw [map_mul, ← left_b_adj M i, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have e2 : F.regular.balancing M.bim F.toSeparability (i, m) (j, m') =
      ∑ l, F.τ (F.b i * (F.b j * F.b l)) * M.bim.left (F.b l) m m' := by
    rw [RefBimodule.balancing, Matrix.sum_apply]
    rfl
  have e3 : M.bim.left (F.b i * F.b j) m m' =
      ∑ l, F.τ (F.b i * (F.b j * F.b l)) * M.bim.left (F.b l) m m' := by
    rw [left_expand M (F.b i * F.b j), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, F.trace_comm (F.b l) (F.b i * F.b j), mul_assoc]
  exact e1.trans (e3.trans e2.symm)

/-- The range projection of the adjoint right action map is the balancing projection of `M ⊗ K`. -/
theorem actR_adj_mul (M : BimCat F) :
    (actR M)ᴴ * actR M = M.bim.balancing F.regular F.toSeparability := by
  ext ⟨m, i⟩ ⟨m', j⟩
  have e1 : ((actR M)ᴴ * actR M) (m, i) (m', j) = M.bim.right (op (F.b j * F.b i)) m m' := by
    rw [op_mul, map_mul, ← right_b_adj M i, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have e2 : M.bim.balancing F.regular F.toSeparability (m, i) (m', j) =
      ∑ l, M.bim.right (op (F.b l)) m m' * F.τ (F.b i * (F.b l * F.b j)) := by
    rw [RefBimodule.balancing, Matrix.sum_apply]
    rfl
  have e3 : M.bim.right (op (F.b j * F.b i)) m m' =
      ∑ l, M.bim.right (op (F.b l)) m m' * F.τ (F.b i * (F.b l * F.b j)) := by
    rw [right_expand M (F.b j * F.b i), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    rw [F.trace_comm (F.b i) (F.b l * F.b j)]
    simp only [mul_assoc]
  exact e1.trans (e3.trans e2.symm)

/-- The entry of the left action of `a` on the regular bimodule at `(i, j)` is `τ (b i * (a * b
    j))`. -/
theorem regular_left_apply (a : K) (i j : Fin F.k) :
    F.regular.left a i j = F.τ (F.b i * (a * F.b j)) := rfl

/-- The left action map intertwines the left actions. -/
theorem actL_left (M : BimCat F) (a : K) :
    actL M * (F.regular.left a ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) = M.bim.left a * actL M := by
  ext m ⟨j, m'⟩
  have lhs : (actL M * (F.regular.left a ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ))) m (j, m') =
      ∑ i, F.τ (F.b i * (a * F.b j)) * M.bim.left (F.b i) m m' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [actL, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have rhs : (M.bim.left a * actL M) m (j, m') = M.bim.left (a * F.b j) m m' := by
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [lhs, rhs, left_expand M (a * F.b j), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- The left action map intertwines the right actions. -/
theorem actL_right (M : BimCat F) (c : Kᵐᵒᵖ) :
    actL M * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M.bim.right c) = M.bim.right c * actL M := by
  ext m ⟨j, m'⟩
  have lhs : (actL M * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ M.bim.right c)) m (j, m') =
      (M.bim.left (F.b j) * M.bim.right c) m m' := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, actL, kroneckerMap_apply, Matrix.one_apply,
      Finset.sum_ite_irrel]
  have rhs : (M.bim.right c * actL M) m (j, m') = (M.bim.right c * M.bim.left (F.b j)) m m' := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have hc := M.bim.commute (F.b j) (unop c)
  rw [op_unop] at hc
  exact lhs.trans ((congrArg (fun A => A m m') hc).trans rhs.symm)

/-- The left action map is natural in the bimodule. -/
theorem actL_natural {M N : BimCat F} (f : M ⟶ N) :
    mat f * actL M = actL N * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ mat f) := by
  ext n ⟨j, m'⟩
  have lhs : (mat f * actL M) n (j, m') = (mat f * M.bim.left (F.b j)) n m' := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have rhs : (actL N * ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ mat f)) n (j, m') =
      (N.bim.left (F.b j) * mat f) n m' := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, actL, kroneckerMap_apply, Matrix.one_apply,
      Finset.sum_ite_irrel]
  exact lhs.trans ((congrArg (fun A => A n m') (f.left_comm (F.b j))).trans rhs.symm)

/-- The right action map intertwines the left actions. -/
theorem actR_left (M : BimCat F) (a : K) :
    actR M * (M.bim.left a ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) = M.bim.left a * actR M := by
  ext m ⟨m', j⟩
  have lhs : (actR M * (M.bim.left a ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ))) m (m', j) =
      (M.bim.right (op (F.b j)) * M.bim.left a) m m' := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, actR, kroneckerMap_apply, Matrix.one_apply]
  have rhs : (M.bim.left a * actR M) m (m', j) = (M.bim.left a * M.bim.right (op (F.b j))) m m' := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  exact lhs.trans ((congrArg (fun A => A m m') (M.bim.commute a (F.b j))).symm.trans rhs.symm)

/-- The entry of the right action of `c` on the regular bimodule at `(i, j)` is `τ (b i * (b j *
    c))`. -/
theorem regular_right_apply (c : Kᵐᵒᵖ) (i j : Fin F.k) :
    F.regular.right c i j = F.τ (F.b i * (F.b j * unop c)) := rfl

/-- The right action map intertwines the right actions. -/
theorem actR_right (M : BimCat F) (c : Kᵐᵒᵖ) :
    actR M * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ F.regular.right c) = M.bim.right c * actR M := by
  ext m ⟨m', j⟩
  have lhs : (actR M * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ F.regular.right c)) m (m', j) =
      ∑ i, F.τ (F.b i * (F.b j * unop c)) * M.bim.right (op (F.b i)) m m' := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, actR, kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have rhs : (M.bim.right c * actR M) m (m', j) = M.bim.right (op (F.b j * unop c)) m m' := by
    rw [op_mul, op_unop, map_mul, Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [lhs, rhs, right_expand M (F.b j * unop c), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- The right action map is natural in the bimodule. -/
theorem actR_natural {M N : BimCat F} (f : M ⟶ N) :
    mat f * actR M = actR N * (mat f ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ)) := by
  ext n ⟨m', j⟩
  have lhs : (mat f * actR M) n (m', j) = (mat f * M.bim.right (op (F.b j))) n m' := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have rhs : (actR N * (mat f ⊗ₖ (1 : Matrix (Fin F.k) (Fin F.k) ℂ))) n (m', j) =
      (N.bim.right (op (F.b j)) * mat f) n m' := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, actR, kroneckerMap_apply, Matrix.one_apply]
  exact lhs.trans ((congrArg (fun A => A n m') (f.right_comm (op (F.b j)))).trans rhs.symm)

end BimCat

end SymPlGH.Evaluation.Odd.Chains
