module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence
public import SymPlGH.Evaluation.Odd.Chains.ChainMate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The split dual of the wire (Lemma 15.16: `Wᵛ = Mᵛ ⊗_A pN`)

See Lemmas 15.16 and 13.19 (`W^v := F(V^v)`, the genuine dual) and Lemma 15.16 (through
`W = Np ⊗_A M`, with unitary genuine mates). The genuine mate of the chain is unitary as
soon as the genuine dual of `W` splits compatibly with the cups (`chain_mate_unitary`). Here the split
is constructed in the bimodules:

* `conjHom_dualEv`: the conjugate `f̄` of a map of bimodules is its transpose for the genuine duals,
  `(f̄ ⊗ 1) ev_Y = (1 ⊗ f^*) ev_X`; `adj_conjHom`;
* `splitDual_of_dual`: for an isometry `ι : W → Z` and a unitary `D` from the genuine dual of `Z` to an
  object carrying an evaluation `evZ`, the map `ῑ D` is an isometry satisfying the two cup identities
  with the cup `evZ^*`;
* `frobPairing`, `endPairing`, `scalePairing`, `splitPairing`: the Frobenius pairing of `N`, the
  pairing of `M` with `Mᵛ` by the contraction and the unit of `E`, rescaling, and their tensor pairing
  of `N ⊗ M` with `Mᵛ ⊗ N`, whose evaluation is the adjoint of the split cup
  (`adjoint_splitPairing_ev`); `splitPairing_ev_gram`, `splitPairing_coev_gram`: its Grams, from the
  norm of the unit of `N`, `d d^* = 1`, the Gram of the unit of `E` and the fullness of the position;
* `exists_splitDual`: with the Grams balanced by a rescaling and the dimension of `N ⊗ M`, the
  pairing is unitarily the genuine dual (`rightDualIso_unitary`), which gives the split dual of the
  wire with its cup identities (the fields `ιd`, `ιd_iso`, `s`, `hc₁`, `hc₂` of `ShoreSquares`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The flat evaluation is balanced for the actions in the middle. -/
theorem evFlatD_mul_balancing (Y : BimCat F) :
    evFlatD Y * (dualObj Y).bim.balancing Y.bim F.toSeparability = evFlatD Y := by
  apply RefBimodule.mul_balancing_of_balanced
  intro a
  change Y.dualEvFlat * ((Y.bim.left a)ᵀ ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) =
    Y.dualEvFlat * ((1 : Matrix Y.bim.ι Y.bim.ι ℂ) ⊗ₖ Y.bim.left a)
  unfold dualEvFlat
  rw [famRows_mul_kron, famRows_mul_kron]
  congr 1; funext i
  rw [transpose_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul, Y.bim.commute]

/-- The flat dual evaluation absorbs the range projection of the balanced embedding. -/
theorem evFlatD_E_E (Y : BimCat F) :
    evFlatD Y * (bc (dualObj Y) Y).E * (bc (dualObj Y) Y).Eᴴ = evFlatD Y := by
  rw [Matrix.mul_assoc, (bc (dualObj Y) Y).range, evFlatD_mul_balancing]

/-- **The conjugate of a map is its transpose for the genuine duals**:
`(f̄ ⊗ 1) ev_Y = (1 ⊗ f^*) ev_X` on `Xᵛ ⊗ Y`. -/
theorem conjHom_dualEv {X Y : BimCat F} (f : X ⟶ Y) :
    (conjHom f ▷ Y) ≫ Y.dualEv = (dualObj X ◁ adj f) ≫ X.dualEv := by
  apply mat_injective
  rw [mat_comp, mat_comp, mat_dualEv, mat_dualEv, mat_whiskerRight', mat_whiskerLeft']
  unfold tmat
  have key : evFlatD Y * (mat (conjHom f) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) =
      evFlatD X * ((1 : Matrix (dualObj X).bim.ι (dualObj X).bim.ι ℂ) ⊗ₖ mat (adj f)) := by
    change (Y.dualEvFlat * (((mat f)ᴴ)ᵀ ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) :
        Matrix (Fin F.k) (X.bim.ι × Y.bim.ι) ℂ) =
      X.dualEvFlat * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ (mat f)ᴴ)
    ext i ⟨s, t⟩
    have h := congrFun (congrFun ((adj f).right_comm (op (F.b i))) s) t
    change ((mat f)ᴴ * Y.bim.right (op (F.b i))) s t = (X.bim.right (op (F.b i)) * (mat f)ᴴ) s t at h
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [dualEvFlat, famRows_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      transpose_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  calc evFlatD Y * (bc (dualObj Y) Y).E * ((bc (dualObj Y) Y).Eᴴ *
        (mat (conjHom f) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) * (bc (dualObj X) Y).E)
      = (evFlatD Y * (bc (dualObj Y) Y).E * (bc (dualObj Y) Y).Eᴴ) *
        (mat (conjHom f) ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) * (bc (dualObj X) Y).E := by
        simp only [Matrix.mul_assoc]
    _ = evFlatD X * ((1 : Matrix (dualObj X).bim.ι (dualObj X).bim.ι ℂ) ⊗ₖ mat (adj f)) * (bc (dualObj X) Y).E := by
        rw [evFlatD_E_E, key]
    _ = (evFlatD X * (bc (dualObj X) X).E * (bc (dualObj X) X).Eᴴ) *
        ((1 : Matrix (dualObj X).bim.ι (dualObj X).bim.ι ℂ) ⊗ₖ mat (adj f)) * (bc (dualObj X) Y).E := by
        rw [evFlatD_E_E]
    _ = _ := by simp only [Matrix.mul_assoc]; exact (Matrix.mul_assoc _ _ _).symm

/-- The adjoint of the conjugate of a map is the conjugate of the adjoint. -/
theorem adj_conjHom {X Y : BimCat F} (f : X ⟶ Y) : adj (conjHom f) = conjHom (adj f) := by
  apply mat_injective
  rw [mat_adj, mat_conjHom, mat_conjHom, mat_adj, conjTranspose_conjTranspose]
  change ((((mat f)ᴴ)ᵀ)ᴴ : Matrix X.bim.ι Y.bim.ι ℂ) = (mat f)ᵀ
  ext i j
  simp only [conjTranspose_apply, transpose_apply, star_star]

/-- **The split dual from a dual of `N ⊗ M`** (Lemma 15.16, `Wᵛ = Mᵛ ⊗_A pN`): for an isometry
`ι : W → Z` and a unitary `D` from the genuine dual of `Z` to an object `Zd` carrying the evaluation
`evZ` (`(D ⊗ 1) evZ = ev_Z`), the map `ιd = ῑ D` is an isometry whose cup identities with the genuine
dual of `W` hold for the cup `evZ^*`. -/
theorem splitDual_of_dual {W Z Zd : BimCat F} (ι : W ⟶ Z) (hι : ι ≫ adj ι = 𝟙 W)
    (evZ : Zd ⊗ Z ⟶ 𝟙_ (BimCat F)) (D : dualObj Z ⟶ Zd) (hD : (D ▷ Z) ≫ evZ = Z.dualEv)
    (hDu : adj D ≫ D = 𝟙 Zd) (hDu' : D ≫ adj D = 𝟙 _) :
    (conjHom ι ≫ D) ≫ adj (conjHom ι ≫ D) = 𝟙 _ ∧
      adj W.dualEv ≫ ((conjHom ι ≫ D) ▷ W) = adj evZ ≫ (Zd ◁ adj ι) ∧
      adj evZ ≫ (adj (conjHom ι ≫ D) ▷ Z) = adj W.dualEv ≫ (dualObj W ◁ ι) := by
  have hS := conjHom_dualEv ι
  have hS' := conjHom_dualEv (adj ι)
  rw [adj_adj_bim] at hS'
  have hadj : adj (conjHom ι ≫ D) = adj D ≫ conjHom (adj ι) := by
    rw [adj_comp', adj_conjHom]
  refine ⟨?_, ?_, ?_⟩
  · rw [hadj, Category.assoc, reassoc_of% hDu', ← adj_conjHom]
    exact conjHom_iso ι hι
  · -- adjoint form: `(ιd^* ⊗ 1) ev_W = (1 ⊗ ι) evZ`
    have e : (adj (conjHom ι ≫ D) ▷ W) ≫ W.dualEv = (Zd ◁ ι) ≫ evZ := by
      rw [hadj, MonoidalCategory.comp_whiskerRight, Category.assoc, hS',
        ← MonoidalCategory.whisker_exchange_assoc, ← hD, ← MonoidalCategory.comp_whiskerRight_assoc,
        hDu, MonoidalCategory.id_whiskerRight, Category.id_comp]
    have := congrArg adj e
    simp only [adj_comp', adj_whiskerRight_bim, adj_whiskerLeft_bim, adj_adj_bim] at this
    simpa only [hadj, adj_comp', adj_adj_bim, adj_conjHom, MonoidalCategory.comp_whiskerRight,
      Category.assoc] using this
  · have e : ((conjHom ι ≫ D) ▷ Z) ≫ evZ = (dualObj W ◁ adj ι) ≫ W.dualEv := by
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hD, hS]
    have := congrArg adj e
    simp only [adj_comp', adj_whiskerRight_bim, adj_whiskerLeft_bim, adj_adj_bim] at this
    simpa only [hadj, adj_comp', adj_adj_bim, adj_conjHom, MonoidalCategory.comp_whiskerRight,
      Category.assoc] using this

section Pairings

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The second Frobenius snake. -/
theorem frobenius_snake' (N : FrobeniusAlgebra d) :
    (ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ N.obj N.obj N.obj).inv ≫
      ((N.mul ≫ d.adjoint N.unit) ▷ N.obj) ≫ (λ_ N.obj).hom = 𝟙 N.obj := by
  have h := congrArg d.adjoint N.unit_mul
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_id, Category.assoc] at h
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint] at h
  calc (ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ N.obj N.obj N.obj).inv ≫
        ((N.mul ≫ d.adjoint N.unit) ▷ N.obj) ≫ (λ_ N.obj).hom
      = ((ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ N.obj N.obj N.obj).inv ≫
        (N.mul ▷ N.obj)) ≫ (d.adjoint N.unit ▷ N.obj) ≫ (λ_ N.obj).hom := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = 𝟙 N.obj := by rw [copUnit_right]; simpa only [Category.assoc] using h

/-- **The Frobenius pairing** of a special dagger Frobenius algebra with itself: cup `m^* η`, cap
`η^* m`. -/
@[instance_reducible] def frobPairing (N : FrobeniusAlgebra d) : ExactPairing N.obj N.obj where
  coevaluation' := N.unit ≫ d.adjoint N.mul
  evaluation' := N.mul ≫ d.adjoint N.unit
  coevaluation_evaluation' := by
    have h := frobenius_snake' N
    calc _ = (ρ_ N.obj).hom ≫ ((ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫
          (α_ N.obj N.obj N.obj).inv ≫ ((N.mul ≫ d.adjoint N.unit) ▷ N.obj) ≫ (λ_ N.obj).hom) ≫
          (λ_ N.obj).inv := by simp
      _ = _ := by rw [h, Category.id_comp]
  evaluation_coevaluation' := by
    have h := frobenius_snake N
    calc _ = (λ_ N.obj).hom ≫ ((λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫
          (α_ N.obj N.obj N.obj).hom ≫ (N.obj ◁ (N.mul ≫ d.adjoint N.unit)) ≫ (ρ_ N.obj).hom) ≫
          (ρ_ N.obj).inv := by simp
      _ = _ := by rw [h, Category.id_comp]

/-- **The pairing of the cut wire with its dual** by the contraction and the unit of `E = M Mᵛ`. -/
@[instance_reducible] def endPairing (A : EndAlgebra d) (hs : A.Snake) (hsd : A.SnakeDual) :
    ExactPairing A.M A.Md where
  coevaluation' := A.unit
  evaluation' := A.ev
  coevaluation_evaluation' := by
    unfold EndAlgebra.SnakeDual at hsd
    calc _ = (ρ_ A.Md).hom ≫ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫
          (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom) ≫ (λ_ A.Md).inv := by simp
      _ = _ := by rw [hsd, Category.id_comp]
  evaluation_coevaluation' := by
    unfold EndAlgebra.Snake at hs
    calc _ = (λ_ A.M).hom ≫ ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫
          (A.M ◁ A.ev) ≫ (ρ_ A.M).hom) ≫ (ρ_ A.M).inv := by simp
      _ = _ := by rw [hs, Category.id_comp]

/-- A pairing with the evaluation scaled by `t` and the coevaluation by `t⁻¹`. -/
@[instance_reducible] def scalePairing {X Y : C} (p : ExactPairing X Y) {t : ℂ} (ht : t ≠ 0) :
    ExactPairing X Y where
  coevaluation' := t⁻¹ • p.coevaluation'
  evaluation' := t • p.evaluation'
  coevaluation_evaluation' := by
    have h := p.coevaluation_evaluation'
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, smul_smul, mul_inv_cancel₀ ht, one_smul, h]
  evaluation_coevaluation' := by
    have h := p.evaluation_coevaluation'
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, smul_smul, mul_inv_cancel₀ ht, one_smul, h]

/-- The pairing of `N ⊗ M` with `Mᵛ ⊗ N`. -/
@[instance_reducible] def splitPairing (N : FrobeniusAlgebra d) (A : EndAlgebra d) (hs : A.Snake)
    (hsd : A.SnakeDual) : ExactPairing (N.obj ⊗ A.M) (A.Md ⊗ N.obj) :=
  @ExactPairing.tensor C _ _ N.obj A.M N.obj A.Md (frobPairing N) (endPairing A hs hsd)

/-- For an endomorphism algebra with both snake identities, the evaluation of the split pairing is
    the reassociation, then the multiplication of `N` followed by the adjoint unit, then the left
    unitor, then the evaluation of `A`. -/
theorem splitPairing_ev (N : FrobeniusAlgebra d) (A : EndAlgebra d) (hs : A.Snake)
    (hsd : A.SnakeDual) :
    (splitPairing N A hs hsd).evaluation' = (α_ A.Md N.obj (N.obj ⊗ A.M)).hom ≫
      (A.Md ◁ (α_ N.obj N.obj A.M).inv) ≫ (A.Md ◁ ((N.mul ≫ d.adjoint N.unit) ▷ A.M)) ≫
      (A.Md ◁ (λ_ A.M).hom) ≫ A.ev := by
  change 𝟙 _ ⊗≫ A.Md ◁ ((N.mul ≫ d.adjoint N.unit) ▷ A.M) ⊗≫ A.ev = _
  monoidal

/-- The adjoint evaluation of the split pairing is the split cup of the comultiplied unit and the
    adjoint evaluation. -/
theorem adjoint_splitPairing_ev (N : FrobeniusAlgebra d) (A : EndAlgebra d) (hs : A.Snake)
    (hsd : A.SnakeDual) :
    d.adjoint (splitPairing N A hs hsd).evaluation' =
      splitCup (N.unit ≫ d.adjoint N.mul) (d.adjoint A.ev) := by
  have hl : ∀ X : C, d.adjoint (λ_ X).hom = (λ_ X).inv := fun X => d.adjoint_leftUnitor X
  rw [splitPairing_ev]
  unfold splitCup
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, hl, d.adjoint_adjoint, Category.assoc]

/-- **The Gram of the evaluation of the split pairing**: `q` when `η^* η = q` and `d d^* = 1`. -/
theorem splitPairing_ev_gram (N : FrobeniusAlgebra d) (A : EndAlgebra d) (hs : A.Snake)
    (hsd : A.SnakeDual) (he : A.EvNorm) {q : ℂ} (hη : N.unit ≫ d.adjoint N.unit = q • 𝟙 (𝟙_ C)) :
    d.adjoint (splitPairing N A hs hsd).evaluation' ≫ (splitPairing N A hs hsd).evaluation' =
      q • 𝟙 (𝟙_ C) := by
  unfold EndAlgebra.EvNorm at he
  have cc : N.unit ≫ d.adjoint N.mul ≫ N.mul ≫ d.adjoint N.unit = q • 𝟙 (𝟙_ C) := by
    rw [← Category.assoc (d.adjoint N.mul), N.special, Category.id_comp, hη]
  rw [adjoint_splitPairing_ev, splitPairing_ev]
  unfold splitCup
  calc _ = d.adjoint A.ev ≫ (A.Md ◁ ((λ_ A.M).inv ≫
        ((N.unit ≫ d.adjoint N.mul ≫ N.mul ≫ d.adjoint N.unit) ▷ A.M) ≫ (λ_ A.M).hom)) ≫ A.ev := by
        simp only [MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = _ := by
        rw [cc, MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, MonoidalLinear.whiskerLeft_smul,
          MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, he]

/-- **The Gram of the coevaluation of the split pairing**: from the Gram `κ w` of the unit of `E` and
the fullness of `w` in `N` with constant `h'`. -/
theorem splitPairing_coev_gram (N : FrobeniusAlgebra d) (A : EndAlgebra d) (hs : A.Snake)
    (hsd : A.SnakeDual) {q κ h' : ℂ} (hh : h' ≠ 0) (w : 𝟙_ C ⟶ 𝟙_ C)
    (hη : N.unit ≫ d.adjoint N.unit = q • 𝟙 (𝟙_ C))
    (hU : A.unit ≫ d.adjoint A.unit = κ • w)
    (full : h' • (d.adjoint N.mul ≫ (unitRight w N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj) :
    (splitPairing N A hs hsd).coevaluation' ≫ d.adjoint (splitPairing N A hs hsd).coevaluation' =
      (κ * h'⁻¹ * q) • 𝟙 (𝟙_ C) := by
  have f' : d.adjoint N.mul ≫ (unitRight w N.obj ▷ N.obj) ≫ N.mul = h'⁻¹ • 𝟙 N.obj := by
    rw [← full, smul_smul, inv_mul_cancel₀ hh, one_smul]
  have ec : (splitPairing N A hs hsd).coevaluation' = (N.unit ≫ d.adjoint N.mul) ≫
      ((ρ_ N.obj).inv ▷ N.obj) ≫ ((N.obj ◁ A.unit) ▷ N.obj) ≫ ((α_ N.obj A.M A.Md).inv ▷ N.obj) ≫
      (α_ (N.obj ⊗ A.M) A.Md N.obj).hom := by
    change (N.unit ≫ d.adjoint N.mul) ⊗≫ ((N.obj ◁ A.unit) ▷ N.obj) ⊗≫
      𝟙 ((N.obj ⊗ A.M) ⊗ (A.Md ⊗ N.obj)) = _
    monoidal
  have hr : ∀ X : C, d.adjoint (ρ_ X).inv = (ρ_ X).hom := fun X => by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [ec]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, hr, d.adjoint_adjoint, Category.assoc]
  calc _ = N.unit ≫ d.adjoint N.mul ≫ (((ρ_ N.obj).inv ≫ (N.obj ◁ (A.unit ≫ d.adjoint A.unit)) ≫
        (ρ_ N.obj).hom) ▷ N.obj) ≫ N.mul ≫ d.adjoint N.unit := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
        monoidal
    _ = κ • (N.unit ≫ (d.adjoint N.mul ≫ (unitRight w N.obj ▷ N.obj) ≫ N.mul) ≫
        d.adjoint N.unit) := by
        rw [hU]
        simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          MonoidalLinear.smul_whiskerRight, Category.assoc]
        rfl
    _ = _ := by
        rw [f', Linear.smul_comp, Category.id_comp, Linear.comp_smul, hη, smul_smul, smul_smul]

end Pairings

/-- **The split dual of the wire** (Lemma 15.16: `Wᵛ = Mᵛ ⊗_A pN`): for an isometry `ι : W → N ⊗ M`,
the pairing of `N ⊗ M` with `Mᵛ ⊗ N` (the Frobenius pairing of `N`, the contraction of `M`), rescaled
by `t` so that its two Grams agree and match the dimension, is unitarily the genuine dual of `N ⊗ M`
(`rightDualIso_unitary`); then `ιd = ῑ D` satisfies the cup identities of `chain_mate_unitary`
with `s = t̄`. -/
theorem exists_splitDual {W : BimCat F} (N : FrobeniusAlgebra (bimMonoidalDagger (F := F)))
    (A : EndAlgebra (bimMonoidalDagger (F := F))) (hs : A.Snake) (hsd : A.SnakeDual) (he : A.EvNorm)
    (ι : W ⟶ N.obj ⊗ A.M) (hι : ι ≫ adj ι = 𝟙 W) {q κ h' c t : ℂ} (hh : h' ≠ 0) (ht : t ≠ 0)
    (w : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (hη : N.unit ≫ adj N.unit = q • 𝟙 _)
    (hU : A.unit ≫ adj A.unit = κ • w)
    (full : h' • (adj N.mul ≫ (unitRight w N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj)
    (hc₁ : star t * t * q = c) (hc₂ : t⁻¹ * star t⁻¹ * (κ * h'⁻¹ * q) = c)
    (hdim : (Fintype.card (dualObj (N.obj ⊗ A.M)).bim.ι : ℂ) = c * F.k) :
    ∃ ιd : dualObj W ⟶ A.Md ⊗ N.obj, ιd ≫ adj ιd = 𝟙 _ ∧
      adj W.dualEv ≫ (ιd ▷ W) =
        (star t • splitCup (N.unit ≫ adj N.mul) (adj A.ev)) ≫ ((A.Md ⊗ N.obj) ◁ adj ι) ∧
      (star t • splitCup (N.unit ≫ adj N.mul) (adj A.ev)) ≫ (adj ιd ▷ (N.obj ⊗ A.M)) =
        adj W.dualEv ≫ (dualObj W ◁ ι) := by
  let p := scalePairing (splitPairing N A hs hsd) ht
  have adj_smul' : ∀ {X Y : BimCat F} (a : ℂ) (f : X ⟶ Y), adj (a • f) = star a • adj f := by
    intro X Y a f
    apply mat_injective
    rw [mat_adj, mat_smul_bim, mat_smul_bim, mat_adj, conjTranspose_smul]
  have hev : adj (splitPairing N A hs hsd).evaluation' ≫ (splitPairing N A hs hsd).evaluation' =
      q • 𝟙 _ := splitPairing_ev_gram N A hs hsd he hη
  have hco : (splitPairing N A hs hsd).coevaluation' ≫ adj (splitPairing N A hs hsd).coevaluation' =
      (κ * h'⁻¹ * q) • 𝟙 _ := splitPairing_coev_gram N A hs hsd hh w hη hU full
  have hε : adj p.evaluation' ≫ p.evaluation' = c • 𝟙 _ := by
    change adj (t • (splitPairing N A hs hsd).evaluation') ≫ (t • (splitPairing N A hs hsd).evaluation') = _
    rw [adj_smul', Linear.smul_comp, Linear.comp_smul, hev, smul_smul, smul_smul, ← hc₁]
  have hη' : p.coevaluation' ≫ adj p.coevaluation' = c • 𝟙 _ := by
    change (t⁻¹ • (splitPairing N A hs hsd).coevaluation') ≫
      adj (t⁻¹ • (splitPairing N A hs hsd).coevaluation') = _
    rw [adj_smul', Linear.smul_comp, Linear.comp_smul, hco, smul_smul, smul_smul, ← hc₂]
  let D := (rightDualIso (dualPairing (N.obj ⊗ A.M)) p).hom
  have hD : (D ▷ (N.obj ⊗ A.M)) ≫ p.evaluation' = (N.obj ⊗ A.M).dualEv := by
    have h := @rightAdjointMate_comp_evaluation _ _ _ (N.obj ⊗ A.M) (N.obj ⊗ A.M)
      (HasRightDual.mk (rightDual := A.Md ⊗ N.obj) (exact := p))
      (HasRightDual.mk (rightDual := dualObj (N.obj ⊗ A.M)) (exact := dualPairing _)) (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  have hDu' : D ≫ adj D = 𝟙 _ := rightDualIso_unitary p c hε hη' hdim
  have hDu : adj D ≫ D = 𝟙 _ := by
    have e2 := (rightDualIso (dualPairing (N.obj ⊗ A.M)) p).inv_hom_id
    have hE : adj D = (rightDualIso (dualPairing (N.obj ⊗ A.M)) p).inv := by
      calc adj D = ((rightDualIso (dualPairing (N.obj ⊗ A.M)) p).inv ≫ D) ≫ adj D := by
            rw [e2, Category.id_comp]
        _ = _ := by rw [Category.assoc, hDu', Category.comp_id]
    rw [hE]
    exact e2
  obtain ⟨i1, i2, i3⟩ := splitDual_of_dual ι hι p.evaluation' D hD hDu hDu'
  have ea : adj p.evaluation' = star t • splitCup (N.unit ≫ adj N.mul) (adj A.ev) := by
    change adj (t • (splitPairing N A hs hsd).evaluation') = _
    rw [adj_smul']
    congr 1
    exact adjoint_splitPairing_ev N A hs hsd
  exact ⟨conjHom ι ≫ D, i1, by rw [i2, ea], by rw [← ea, i3]⟩

end SymPlGH.Evaluation.Odd.Chains.BimCat
