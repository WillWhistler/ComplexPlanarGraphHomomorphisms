module

public import SymPlGH.Paper.Section15StepsCapsUncutColsTrue

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: caps of two letters through their diagonal

For a mirror string `c c̄` of two letters, the cap of the letters, after the first letter is multiplied by `b` and the
last by `e` (elements of `𝒩 ⊗ A`), depends only on the diagonal `x ↦ Z(·, x, x)` of the vector: the copying of `A`
into the two letters is a map of carriers, so the lists of `e` pass the two letters as they pass the diagonal letter
`A`. Both the junction cap of `(Vᵛ)^p ⊗ V^p` and the trace of the host are of this form.

* `deltaStr`, `deltaStr_hom`: the diagonal of a string of two letters, a map of carriers;
* `capTwo`, `capTwo_eq`: the cap after the multiplications is the contraction `Ξ` of the diagonal;
* `junctionCap_eq_capTwo`, `hostTr_eq_capTwo`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "tv" => Evaluation.Frames.tensorVec

/-- **The diagonal of a string of two letters**: `e_x ⊗ e_{x'} ↦ [x = x'] e_x`. -/
def deltaStr (c : Bool) : Matrix (Fin q) (strType q [c, !c]) ℂ :=
  (coordinateCopy (C := Fin q))ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.rightUnitorMat (Fin q))

include M in
/-- **The diagonal of a mirror string of two letters is a map of carriers.** -/
theorem deltaStr_hom (c : Bool) :
    Carrier.Hom ((KK).strCarrier [c, !c]) M.AR (deltaStr (q := q) c) := by
  cases c
  · exact (Carrier.Hom.kron (Carrier.Hom.id M.Rv) (Carrier.hom_rightUnitor M.R1)).comp M.copyRvR1_hom.adjoint
  · exact (Carrier.Hom.kron (Carrier.Hom.id M.R1) (Carrier.hom_rightUnitor M.Rv)).comp M.copyR1Rv_hom.adjoint

theorem deltaMat_mulVec_apply (Z : NN × (Fin q × (Fin q × Unit)) → ℂ) (h : NN) (x : Fin q) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ ((coordinateCopy (C := Fin q))ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.rightUnitorMat (Fin q)))) *ᵥ Z) (h, x) = Z (h, (x, (x, ()))) := by
  have e1 : ∀ (Y : NN × (Fin q × Fin q) → ℂ), (((1 : Matrix NN NN ℂ) ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) *ᵥ Y) (h, x) =
      Y (h, (x, x)) := by
    intro Y
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have e2 : ∀ (y z : Fin q), (((1 : Matrix NN NN ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      Carrier.rightUnitorMat (Fin q))) *ᵥ Z) (h, (y, z)) = Z (h, (y, (z, ()))) := by
    intro y z
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Carrier.rightUnitorMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Fintype.univ_punit, Finset.sum_singleton]
    simp
  rw [← Matrix.mul_one (1 : Matrix NN NN ℂ), Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, e1]
  exact e2 x x

theorem deltaStr_mulVec_apply (c : Bool) (Z : NN × strType q [c, !c] → ℂ) (h : NN) (x : Fin q) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) c) *ᵥ Z) (h, x) = Z (h, (x, (x, ()))) :=
  deltaMat_mulVec_apply M k Z h x

/-- **The contraction `Ξ_{b,e}` of a diagonal**: `f ↦ ∑ₓ b · f · e` at the letter `x`, the lists carried to the left
through the letter `A`. -/
def capXi (b e f : NN × Fin q → ℂ) : NN → ℂ :=
  fun g => ∑ x : Fin q, (adjRight (OF) (listL k) M.AR
    (fun h => (adjRight (OF) (listL k) M.AR (fun h' => e (h', x)) *ᵥ f) (h, x)) *ᵥ b) (g, x)

/-- **The cap of a string of two letters after the multiplications of its letters.** -/
def capTwo (c : Bool) (b e : NN × Fin q → ℂ) (Z : NN × strType q [c, !c] → ℂ) : NN → ℂ :=
  fun g => (((1 : Matrix NN NN ℂ) ⊗ₖ capLeg q c) *ᵥ
    firstProdColumn M k c [!c] b (lastProdColumn M k [c] (!c) Z e)) (g, ())

theorem legCapVec_mulVec_apply (Z : NN × (Fin q × (Fin q × Unit)) → ℂ) (g : NN) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ legCapVec q) *ᵥ Z) (g, ()) = ∑ x : Fin q, Z (g, (x, (x, ()))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, legCapVec,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fintype.univ_punit, Finset.sum_singleton]
  simp

theorem capLeg_mulVec_apply (c : Bool) (Z : NN × strType q [c, !c] → ℂ) (g : NN) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ capLeg q c) *ᵥ Z) (g, ()) = ∑ x : Fin q, Z (g, (x, (x, ()))) :=
  legCapVec_mulVec_apply M k Z g

/-- **The cap after the multiplications is the contraction of the diagonal** (the copying is a map of carriers). -/
theorem capTwo_eq (c : Bool) (b e : NN × Fin q → ℂ) (Z : NN × strType q [c, !c] → ℂ) :
    capTwo M k c b e Z = capXi M k b e (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) c) *ᵥ Z) := by
  funext g
  rw [capTwo, capLeg_mulVec_apply, capXi]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [firstProd_applyColumn]
  congr 2
  funext h
  erw [lastProd_applyColumn]
  have hc := adjRight_carrierHom (listL k) _ _ _ (deltaStr_hom M c) (fun h' => e (h', x))
  have e1 := congrFun (congrArg (fun A => A *ᵥ Z) hc) (h, x)
  simp only [← Matrix.mulVec_mulVec] at e1
  rw [deltaStr_mulVec_apply M k c] at e1
  exact e1

/-- **The junction cap is a cap of two letters**: `⟨b · β, γ · e⟩` is the cap of `β γ` after the multiplications of
its letters. -/
theorem junctionCap_eq_capTwo (b e : NN × Fin q → ℂ) (β : NN × strType q [false] → ℂ) (γ : NN × strType q [true] → ℂ) :
    junctionCap M k (firstProdColumn M k false [] b β) (lastProdColumn M k [] true γ e) =
      capTwo M k false b e (strConcat (KK) (listL k) [false] [true] *ᵥ tv β γ) := by
  have h1 := firstProd_strConcatColumn M k false [] [true] b β (lastProdColumn M k [] true γ e)
  have h2 := lastProd_strConcatColumn M k false [] true β γ e
  funext g
  rw [junctionCap, capTwo]
  change (((1 : Matrix NN NN ℂ) ⊗ₖ capLeg q false) *ᵥ (strConcat (KK) (listL k) [false] [true] *ᵥ
    tv (firstProdColumn M k false [] b β) (lastProdColumn M k [] true γ e))) (g, ()) = _
  rw [← h1]
  erw [← h2]
  rfl

/-- **The trace of the host is a cap of two letters.** -/
theorem hostTr_eq_capTwo (b e : NN × Fin q → ℂ) (W : NN × strType q [true, false] → ℂ) :
    hostTr M k (firstProdColumn M k true [false] b (lastProdColumn M k [true] false W e)) = capTwo M k true b e W :=
  rfl

end SymPlGH.Paper.Section15Steps.Corner
