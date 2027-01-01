module

public import SymPlGH.Paper.Section15StepsStringsAssoc
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws

/-!
# Section 15.11: maps of the letters of a string and the concatenation

A map `f : S → S'` of strings that is natural for the passage of the list (a map of carriers) commutes
with the concatenation: on the first string, `(1 ⊗ (f ⊗ 1)) ε_{S, U} = ε_{S', U} ((1 ⊗ f) ⊗ 1)`
(`strConcat_mapFirst`); on the second string any map does, since the concatenation carries only the list
of the second string, `(1 ⊗ (1 ⊗ f)) ε_{U, S} = ε_{U, S'} (1 ⊗ (1 ⊗ f))` (`strConcat_mapSecond`). On the
empty first string the concatenation is the left action (`strConcat_nil_apply'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- A map of the first string `S → S'` beside the identity of `U`, on the string `S U`. -/
def appendLeftMap {S S' : List Bool} (U : List Bool) (f : Matrix (strType q S') (strType q S) ℂ) :
    Matrix (strType q (S' ++ U)) (strType q (S ++ U)) ℂ :=
  (f ⊗ₖ (1 : Matrix (strType q U) (strType q U) ℂ)).submatrix (strAppendEquiv S' U) (strAppendEquiv S U)

/-- A map of the second string `S → S'` beside the identity of `U`, on the string `U S`. -/
def appendRightMap (U : List Bool) {S S' : List Bool} (f : Matrix (strType q S') (strType q S) ℂ) :
    Matrix (strType q (U ++ S')) (strType q (U ++ S)) ℂ :=
  ((1 : Matrix (strType q U) (strType q U) ℂ) ⊗ₖ f).submatrix (strAppendEquiv U S') (strAppendEquiv U S)

/-- **A natural map of the first string commutes with the concatenation.** -/
theorem strConcat_mapFirst {S S' : List Bool} (U : List Bool) (f : Matrix (strType q S') (strType q S) ℂ)
    (hf : Carrier.Hom (K.strCarrier S) (K.strCarrier S') f) :
    ((1 : Matrix G G ℂ) ⊗ₖ appendLeftMap U f) * strConcat K sort S U =
      strConcat K sort S' U * (((1 : Matrix G G ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix (G × strType q U) (G × strType q U) ℂ)) := by
  have hc := fun η => adjRight_carrierHom sort (K.strCarrier S) (K.strCarrier S') f hf η
  ext ⟨g, t⟩ ⟨⟨g₁, t₁⟩, ⟨g₂, t₂⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g (fun g' _ hg => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hg]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  rw [← (strAppendEquiv S U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [appendLeftMap, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    strConcatTo_apply, cast_eq, Matrix.one_apply]
  have key := congrFun (congrFun (hc (Pi.single g₂ 1)) (g, (strAppendEquiv S' U t).1)) (g₁, t₁)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Prod.mk.injEq, ite_and, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg (Ne.symm hb)) (by simp)] at key
  simp only [if_true, mul_ite, mul_zero] at key
  rw [Finset.sum_eq_single g₁ (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)] at key
  simp only [if_true] at key
  rw [Finset.sum_eq_single g₁ (fun b _ hb => Finset.sum_eq_zero fun _ _ => by rw [if_neg hb]) (by simp)]
  simp only [if_true]
  by_cases ht : (strAppendEquiv S' U t).2 = t₂
  · simp only [ht, if_true]
    exact key
  · simp [ht]

/-- **Any map of the second string commutes with the concatenation.** -/
theorem strConcat_mapSecond (U : List Bool) {S S' : List Bool} (f : Matrix (strType q S') (strType q S) ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ appendRightMap U f) * strConcat K sort U S =
      strConcat K sort U S' * ((1 : Matrix (G × strType q U) (G × strType q U) ℂ) ⊗ₖ ((1 : Matrix G G ℂ) ⊗ₖ f)) := by
  ext ⟨g, t⟩ ⟨⟨g₁, t₁⟩, ⟨g₂, t₂⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g (fun g' _ hg => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hg]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  rw [← (strAppendEquiv U S).symm.sum_comp, Fintype.sum_prod_type]
  simp only [appendRightMap, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    strConcatTo_apply, cast_eq, Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Prod.mk.injEq, ite_and, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g₁ (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single t₁ (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single g₂ (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (strAppendEquiv U S' t).2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  ring

/-- The right action on the empty string, in coordinates. -/
theorem adjRight_nil_entry (η : G → ℂ) (g : G) (u : strType q []) (g' : G) (u' : strType q []) :
    adjRight F sort (K.strCarrier []) η (g, u) (g', u') = ∑ s, F.frameMul sort g (g', s) * η s := by
  have hP : ∀ (u : strType q []) (b s : F.Tup sort) (u' : strType q []),
      F.framePassage (K.strCarrier []) sort (u, b) (s, u') = if b = s then 1 else 0 := by
    intro u b s u'
    change cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) b s u u' = _
    rw [cableBlocks_unitC]
    split_ifs
    · rfl
    · rfl
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, hP, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Associativity on product vectors**: `ε_{S, S' U} (a ⊗ ε_{S', U} (b ⊗ z)) = ε_{S S', U} (ε_{S, S'} (a ⊗ b) ⊗ z)`. -/
theorem strConcat_assoc_mulVec (S S' U V : List Bool) (h₁ : S ++ (S' ++ U) = V) (h₂ : S ++ S' ++ U = V)
    (a : G × strType q S → ℂ) (b : G × strType q S' → ℂ) (z : G × strType q U → ℂ) :
    strConcatTo K sort S (S' ++ U) V h₁ *ᵥ (fun p => a p.1 * (strConcat K sort S' U *ᵥ fun r => b r.1 * z r.2) p.2) =
      strConcatTo K sort (S ++ S') U V h₂ *ᵥ (fun p => (strConcat K sort S S' *ᵥ fun r => a r.1 * b r.2) p.1 * z p.2) := by
  have h := congrArg (fun A => A *ᵥ (fun p : (G × strType q S) × ((G × strType q S') × (G × strType q U)) =>
    a p.1 * (b p.2.1 * z p.2.2))) (strConcat_assoc K sort S S' U V h₁ h₂)
  simp only at h
  rw [← Matrix.mulVec_mulVec, kron_mulVec_prodVec (1 : Matrix (G × strType q S) (G × strType q S) ℂ)
    (strConcat K sort S' U) a (fun r => b r.1 * z r.2), Matrix.one_mulVec, Matrix.submatrix_mulVec_equiv,
    ← Matrix.mulVec_mulVec] at h
  rw [h]
  have e : ((fun p : (G × strType q S) × ((G × strType q S') × (G × strType q U)) => a p.1 * (b p.2.1 * z p.2.2)) ∘
      (Equiv.prodAssoc (G × strType q S) (G × strType q S') (G × strType q U)).symm.symm) =
      fun p => (fun r : (G × strType q S) × (G × strType q S') => a r.1 * b r.2) p.1 * z p.2 := by
    funext p; simp [mul_assoc]
  rw [e, Function.comp_id, kron_mulVec_prodVec (strConcat K sort S S')
    (1 : Matrix (G × strType q U) (G × strType q U) ℂ) (fun r => a r.1 * b r.2) z, Matrix.one_mulVec]

/-- The concatenation onto the empty first string is the left action. -/
theorem strConcat_nil_mulVec (S : List Bool) (lam : G → ℂ) (d : G × strType q S → ℂ) :
    strConcat K sort [] S *ᵥ (fun p => lam p.1.1 * d p.2) = adjLeft (Y := strType q S) F sort lam *ᵥ d := by
  funext p
  obtain ⟨g, t⟩ := p
  rw [strConcat_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, adjRight_nil_entry, adjLeft, Matrix.kroneckerMap_apply,
    listLeft, leftMulM, Matrix.of_apply, Matrix.one_apply, sum_strNil]
  have ht : (strAppendEquiv [] S t).2 = t := rfl
  rw [ht]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ite_mul, zero_mul, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

end SymPlGH.Paper.Section15Steps
