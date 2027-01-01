module

public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# The passage of a code through the points of a commutative algebra inside a carrier

Let `P` be a magic passage of a code (points `U`) through a space `ι` carrying a product `m` and a unit `u`, and let
`emb : ι ← I` be an isometry onto a space of points: orthonormal vectors that multiply as the coordinate algebra of `I`
up to one scale, `m (emb ⊗ emb) = λ emb Δᴴ` with `Δ` the coordinate copy of `I`, and whose sum is a multiple of the
unit. If the blocks of `P` keep the span of the points, are natural for the product
(`P_(a b) m = m Σ_c P_(a c) ⊗ P_(c b)`) and fix or kill the unit, then the restriction `M` of `P` to the points
satisfies:

* `keep_of_blocks`: `P` keeps the range of the points (the carrier form);
* `restrict_unitFlip`: every block of `M` fixes or kills the constant vector of the points;
* `restrict_adjoint_unitFlip`: every block of `Mᴴ` fixes or kills the constant vector of the code;
* `restrict_adjoint_magic`: `Mᴴ` is a magic array: read with the points as labels, the passage is natural for the
  coordinate algebra of the points, and a unitary passage natural for a coordinate copy and its unit is magic.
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

/-- **The passage keeps the range of the points** when every block commutes with the projection onto it. -/
theorem keep_of_blocks (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b) :
    P * ((1 : Matrix U U ℂ) ⊗ₖ (emb * embᴴ)) = ((emb * embᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * P :=
  (matrixCarrierNaturality_iff_block P P (emb * embᴴ)).mpr hK

theorem restrict_slide (emb_iso : embᴴ * emb = 1)
    (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b) (a b : U) :
    passageBlock P a b * emb = emb * passageBlock (restrictProbePassage emb P) a b :=
  restrictProbePassage_block_slide_of_projection P emb emb_iso (keep_of_blocks hK) a b

/-- The restricted blocks are self-adjoint. -/
theorem restrict_block_herm (hP : CheckerboardBlockProjections P) (a b : U) :
    (passageBlock (restrictProbePassage emb P) a b)ᴴ = passageBlock (restrictProbePassage emb P) a b := by
  rw [restrictProbePassage_block, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (hP.hermitian a b).eq, Matrix.mul_assoc]

theorem restrict_entry_conj (hP : CheckerboardBlockProjections P) (a b : U) (i j : I) :
    star (passageBlock (restrictProbePassage emb P) a b i j) = passageBlock (restrictProbePassage emb P) a b j i := by
  have h := congrFun (congrFun (restrict_block_herm (emb := emb) hP a b) j) i
  rw [conjTranspose_apply] at h
  exact h

/-- **The blocks of the restriction fix or kill the constant vector of the points.** -/
theorem restrict_unitFlip (emb_iso : embᴴ * emb = 1)
    (u : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (hu : emb *ᵥ (fun _ : I => (1 : ℂ)) = c • u)
    (hPu : ∀ a b, passageBlock P a b *ᵥ u = if a = b then u else 0) (a b : U) :
    passageBlock (restrictProbePassage emb P) a b *ᵥ (fun _ : I => (1 : ℂ)) =
      if a = b then (fun _ : I => (1 : ℂ)) else 0 := by
  have hback : embᴴ *ᵥ u = c⁻¹ • (fun _ : I => (1 : ℂ)) := by
    have e := congrArg (fun v => embᴴ *ᵥ v) hu
    simp only [Matrix.mulVec_mulVec, emb_iso, Matrix.one_mulVec, Matrix.mulVec_smul] at e
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [restrictProbePassage_block, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hPu]
  split_ifs
  · rw [Matrix.mulVec_smul, hback, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · simp

/-- **The blocks of the inverse restriction fix or kill the constant vector of the code.** -/
theorem restrict_adjoint_unitFlip (emb_iso : embᴴ * emb = 1) (hP : CheckerboardBlockProjections P) (i j : I) :
    passageBlock (restrictProbePassage emb P)ᴴ i j *ᵥ (fun _ : U => (1 : ℂ)) =
      if i = j then (fun _ : U => (1 : ℂ)) else 0 := by
  funext b
  have hsum : ∑ x, passageBlock (restrictProbePassage emb P) x b = 1 := by
    simp only [restrictProbePassage_block]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hP.columnSum, Matrix.mul_one, emb_iso]
  have e := congrFun (congrFun hsum j) i
  rw [Matrix.sum_apply, Matrix.one_apply] at e
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock, conjTranspose_apply]
  have e' : ∑ x, star (restrictProbePassage emb P (j, x) (b, i)) = star (if j = i then (1 : ℂ) else 0) := by
    rw [← e, star_sum]; rfl
  rw [e']
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The product law on the points: `Q_(a b) Δᴴ = Δᴴ Σ_c Q_(a c) ⊗ Q_(c b)`. -/
theorem restrict_copy (emb_iso : embᴴ * emb = 1)
    (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b)
    (m : Matrix ι (ι × ι) ℂ) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : m * (emb ⊗ₖ emb) = lam • (emb * (coordinateCopy (C := I))ᴴ))
    (hnat : ∀ a b, passageBlock P a b * m = m * ∑ c, passageBlock P a c ⊗ₖ passageBlock P c b) (a b : U) :
    passageBlock (restrictProbePassage emb P) a b * (coordinateCopy (C := I))ᴴ =
      (coordinateCopy (C := I))ᴴ * ∑ c, passageBlock (restrictProbePassage emb P) a c ⊗ₖ
        passageBlock (restrictProbePassage emb P) c b := by
  set Q := fun x y => passageBlock (restrictProbePassage emb P) x y
  have sl := restrict_slide emb_iso hK
  have lhs : embᴴ * passageBlock P a b * m * (emb ⊗ₖ emb) = lam • (Q a b * (coordinateCopy (C := I))ᴴ) := by
    rw [Matrix.mul_assoc, hm, Matrix.mul_smul, ← Matrix.mul_assoc]
    rfl
  have rhs : embᴴ * passageBlock P a b * m * (emb ⊗ₖ emb) =
      lam • ((coordinateCopy (C := I))ᴴ * ∑ c, Q a c ⊗ₖ Q c b) := by
    rw [Matrix.mul_assoc embᴴ, hnat, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sum_mul]
    have e : ∀ c, (passageBlock P a c ⊗ₖ passageBlock P c b) * (emb ⊗ₖ emb) = (emb ⊗ₖ emb) * (Q a c ⊗ₖ Q c b) := by
      intro c
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl, sl]
    simp only [e]
    rw [← Matrix.mul_sum, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc embᴴ m, hm, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, emb_iso, Matrix.one_mul]
  have := lhs.symm.trans rhs
  exact smul_right_injective _ hlam this

theorem adj_entry (hP : CheckerboardBlockProjections P) (i j : I) (x y : U) :
    passageBlock (restrictProbePassage emb P)ᴴ i j x y = passageBlock (restrictProbePassage emb P) y x i j := by
  change star (restrictProbePassage emb P (j, y) (x, i)) = _
  exact restrict_entry_conj hP y x j i

theorem copyH_apply (w : I) (p : I × I) :
    (coordinateCopy (C := I))ᴴ w p = if p = (w, w) then 1 else 0 := by
  rw [conjTranspose_apply, coordinateCopy]
  split_ifs <;> simp

/-- **The inverse restriction is a magic array.** -/
theorem restrict_adjoint_magic (emb_iso : embᴴ * emb = 1) (hP : CheckerboardBlockProjections P)
    (hK : ∀ a b, passageBlock P a b * (emb * embᴴ) = (emb * embᴴ) * passageBlock P a b)
    (u : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (hu : emb *ᵥ (fun _ : I => (1 : ℂ)) = c • u)
    (hPu : ∀ a b, passageBlock P a b *ᵥ u = if a = b then u else 0)
    (m : Matrix ι (ι × ι) ℂ) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : m * (emb ⊗ₖ emb) = lam • (emb * (coordinateCopy (C := I))ᴴ))
    (hnat : ∀ a b, passageBlock P a b * m = m * ∑ c, passageBlock P a c ⊗ₖ passageBlock P c b) :
    CheckerboardBlockProjections (restrictProbePassage emb P)ᴴ := by
  have un := restrictProbePassage_unitary_of_projection P emb emb_iso hP.unitary.1 (keep_of_blocks hK)
  have uf := restrict_unitFlip emb_iso u c hc hu hPu
  have cp := restrict_copy emb_iso hK m lam hlam hm hnat
  refine checkerboardBlockProjections_of_copyNatural _ ?_ ?_ ?_ ?_
  · rw [conjTranspose_conjTranspose]; exact un.2
  · rw [conjTranspose_conjTranspose]; exact un.1
  · rw [matrixPassNatural_iff_block]
    rintro v ⟨j, k⟩
    ext x y
    have e := congrFun (congrFun (cp y x) v) (k, j)
    simp only [Matrix.mul_apply, copyH_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, copyH_apply, Fintype.sum_prod_type, Prod.mk.injEq,
      ite_mul, one_mul, zero_mul, passageBlock_successiveCablePassage, Matrix.mul_apply, adj_entry hP]
    have hl : ∀ f : I → ℂ, (∑ z, if j = z ∧ k = z then f z else 0) = ∑ z, if k = z ∧ j = z then f z else 0 :=
      fun f => Finset.sum_congr rfl fun z _ => by simp only [and_comm]
    rw [hl, e]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rfl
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
