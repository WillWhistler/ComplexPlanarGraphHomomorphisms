module

public import SymPlGH.Paper.Section15CentrePointsMagic

/-!
# The passage of a code through the points: the product law with the code passing the first factor first

The same conclusions as `restrict_adjoint_magic`, for the naturality of the product in the orientation of a carrier
homomorphism of `P ⊗ P` into `P` (the code passes the first factor first): `P_(a b) m = m Σ_c P_(c b) ⊗ P_(a c)`.

* `restrict_copy'`: the product law on the points;
* `restrict_adjoint_magic'`: the inverse restriction is a magic array.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {ι U I : Type} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {P : Matrix (ι × U) (U × ι) ℂ} {emb : Matrix ι I ℂ}

/-- The product law on the points, the code passing the first factor first: `Q_(a b) Δᴴ = Δᴴ Σ_c Q_(c b) ⊗ Q_(a c)`. -/
theorem restrict_copy' (emb_iso : embᴴ * emb = 1)
    (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b)
    (m : Matrix ι (ι × ι) ℂ) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : m * (emb ⊗ₖ emb) = lam • (emb * (coordinateCopy (C := I))ᴴ))
    (hnat : ∀ a b, passageBlock P a b * m = m * ∑ c, passageBlock P c b ⊗ₖ passageBlock P a c) (a b : U) :
    passageBlock (restrictProbePassage emb P) a b * (coordinateCopy (C := I))ᴴ =
      (coordinateCopy (C := I))ᴴ * ∑ c, passageBlock (restrictProbePassage emb P) c b ⊗ₖ
        passageBlock (restrictProbePassage emb P) a c := by
  set Q := fun x y => passageBlock (restrictProbePassage emb P) x y
  have sl := restrict_slide emb_iso hK
  have lhs : embᴴ * passageBlock P a b * m * (emb ⊗ₖ emb) = lam • (Q a b * (coordinateCopy (C := I))ᴴ) := by
    rw [Matrix.mul_assoc, hm, Matrix.mul_smul, ← Matrix.mul_assoc]
    rfl
  have rhs : embᴴ * passageBlock P a b * m * (emb ⊗ₖ emb) =
      lam • ((coordinateCopy (C := I))ᴴ * ∑ c, Q c b ⊗ₖ Q a c) := by
    rw [Matrix.mul_assoc embᴴ, hnat, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sum_mul]
    have e : ∀ c, (passageBlock P c b ⊗ₖ passageBlock P a c) * (emb ⊗ₖ emb) = (emb ⊗ₖ emb) * (Q c b ⊗ₖ Q a c) := by
      intro c
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl, sl]
    simp only [e]
    rw [← Matrix.mul_sum, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc embᴴ m, hm, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, emb_iso, Matrix.one_mul]
  have := lhs.symm.trans rhs
  exact smul_right_injective _ hlam this

/-- **The inverse restriction is a magic array**, for the product law with the code passing the first factor first. -/
theorem restrict_adjoint_magic' (emb_iso : embᴴ * emb = 1) (hP : CheckerboardBlockProjections P)
    (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b)
    (u : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (hu : emb *ᵥ (fun _ : I => (1 : ℂ)) = c • u)
    (hPu : ∀ a b, passageBlock P a b *ᵥ u = if a = b then u else 0)
    (m : Matrix ι (ι × ι) ℂ) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : m * (emb ⊗ₖ emb) = lam • (emb * (coordinateCopy (C := I))ᴴ))
    (hnat : ∀ a b, passageBlock P a b * m = m * ∑ c, passageBlock P c b ⊗ₖ passageBlock P a c) :
    CheckerboardBlockProjections (restrictProbePassage emb P)ᴴ := by
  have un := restrictProbePassage_unitary_of_projection P emb emb_iso hP.unitary.1 (keep_of_blocks hK)
  have uf := restrict_unitFlip emb_iso u c hc hu hPu
  have cp := restrict_copy' emb_iso hK m lam hlam hm hnat
  refine checkerboardBlockProjections_of_copyNatural _ ?_ ?_ ?_ ?_
  · rw [conjTranspose_conjTranspose]; exact un.2
  · rw [conjTranspose_conjTranspose]; exact un.1
  · rw [matrixPassNatural_iff_block]
    rintro v ⟨j, k⟩
    ext x y
    have e := congrFun (congrFun (cp y x) v) (j, k)
    simp only [Matrix.mul_apply, copyH_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, copyH_apply, Fintype.sum_prod_type, Prod.mk.injEq,
      ite_mul, one_mul, zero_mul, passageBlock_successiveCablePassage, Matrix.mul_apply, adj_entry hP]
    rw [e]
  · intro a
    ext x y
    have h := congrFun (uf y x) a
    rw [Matrix.sum_apply]
    simp only [adj_entry hP]
    simp only [Matrix.mulVec, dotProduct, mul_one] at h
    rw [h, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]

end SymPlGH.Paper.Section15
