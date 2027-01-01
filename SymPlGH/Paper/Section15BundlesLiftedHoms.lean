module

public import SymPlGH.Paper.Section15StepsLiftsProductLaws
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsCore
public import SymPlGH.Paper.Section15StepsLiftsRuleL5Padding

/-!
# Lemma 15.67: the lift of a homomorphism of objects with products is a homomorphism of the bundles

For two objects with products `m`, `m'` and units `u`, `u'` and a map `f` between them, the lift `f^♮` carries the
bundled product to the bundled product, `f^♮ m̲ = m̲' (f^♮ ⊗ f^♮)`, when `f m = m' (f ⊗ f)`
(`liftedHom_mul`); it carries the lift of the unit to the lift of the unit when `f u = u'` (`liftedHom_unit`); and the
Frobenius forms `u^* m` are compatible, `u'^♮* m̲' (f^♮ ⊗ 1) = u^♮* m̲ (1 ⊗ f^♮*)`, when
`u'^* m' (f ⊗ 1) = u^* m (1 ⊗ f^*)` (`liftedHom_frob`). Maps out of the product of two different lifts that vanish off
the product over `𝒪` are determined by their paddings (`liftedMixed_cancel`).

Paper: Lemma 15.67 (rule (L2)), Lemma 15.17(a); (CA5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]

variable {Xo Xo' Xu : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xu] [DecidableEq Xu]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cXu : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xu)
    (Xu × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo))
    ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo' × Xo'))
    ((Xo' × Xo') × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cXm : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo'))
    ((Xo × Xo') × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
  {Yu : PlaceLift (M := M) (sort := sort) (pc := pc) Xu cXu}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo) cX₂}
  {Y'₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo' × Xo') cX'₂}
  {Ym : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo') cXm}
  {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}

/-- The product of two lifts of `f` carries the projection onto the product over `𝒪`. -/
theorem bal_kron_lift (hf : IsLiftOf Y Y' f fl) :
    (fl ⊗ₖ fl) * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l = balanceWith sort Y'.Λ.bim.r Y'.Λ.bim.l * (fl ⊗ₖ fl) := by
  have e : fl ⊗ₖ fl = ((1 : Matrix Y'.Λ.L Y'.Λ.L ℂ) ⊗ₖ fl) * (fl ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hl := balanceWith_map_left (sort := sort) (rX := Y.Λ.bim.r) (rX' := Y'.Λ.bim.r) (lZ := Y.Λ.bim.l) (A := fl)
    (fun η => (hf.1 η).2)
  have hr := balanceWith_map_right (sort := sort) (rX := Y'.Λ.bim.r) (lZ := Y.Λ.bim.l) (lZ' := Y'.Λ.bim.l) (A := fl)
    (fun η => (hf.1 η).1)
  rw [e, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]

/-- **The lift of a homomorphism carries the bundled product to the bundled product**: if `f m = m' (f ⊗ f)` then
`f^♮ m̲ = m̲' (f^♮ ⊗ f^♮)`. -/
theorem liftedHom_mul (hpc : IsPlace M sort pc) {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ}
    {U' : Matrix (Y'.Λ.L × Y'.Λ.L) Y'₂.Λ.L ℂ} {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}
    {m' : Matrix Xo' (Xo' × Xo') ℂ} {ml' : Matrix Y'.Λ.L Y'₂.Λ.L ℂ}
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)
    (hU' : IsProductLift Y' Y' Y'₂ (1 : Matrix (Xo' × Xo') (Xo' × Xo') ℂ) U') (hml' : IsLiftOf Y'₂ Y' m' ml')
    (hf : IsLiftOf Y Y' f fl) (h : f * m = m' * (f ⊗ₖ f)) :
    fl * (ml * Uᴴ) = ml' * U'ᴴ * (fl ⊗ₖ fl) := by
  refine liftedProduct_cancel_two hU hpc ?_ ?_ ?_
  · rw [Matrix.mul_assoc, liftedProduct_bal hU hml]
  · rw [Matrix.mul_assoc, bal_kron_lift hf, ← Matrix.mul_assoc, liftedProduct_bal hU' hml']
  · have hL : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl * (ml * Uᴴ)) * padProd Y.Λ.φ Y.Λ.φ =
        Y'.Λ.φ * ((f * m) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split fl (ml * Uᴴ), Matrix.mul_assoc, liftedProduct_pad hU hml, ← Matrix.mul_assoc,
        ← hf.2.1, Matrix.mul_assoc, ← kron_one_mul_split]
    have hR : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ml' * U'ᴴ * (fl ⊗ₖ fl)) * padProd Y.Λ.φ Y.Λ.φ =
        Y'.Λ.φ * ((m' * (f ⊗ₖ f)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (ml' * U'ᴴ) (fl ⊗ₖ fl), Matrix.mul_assoc, padProd_one_kron, ← hf.2.1,
        ← padProd_mul_kron, ← Matrix.mul_assoc, liftedProduct_pad hU' hml', Matrix.mul_assoc, ← kron_one_mul_split]
    rw [hL, hR, h]

/-- **The lift of a homomorphism carries the lift of the unit to the lift of the unit**: if `f u = u'` then
`f^♮ u^♮ = u'^♮`. -/
theorem liftedHom_unit (hpc : IsPlace M sort pc) {u : Matrix Xo Xu ℂ} {ul : Matrix Y.Λ.L Yu.Λ.L ℂ}
    {u' : Matrix Xo' Xu ℂ} {ul' : Matrix Y'.Λ.L Yu.Λ.L ℂ} (hul : IsLiftOf Yu Y u ul) (hul' : IsLiftOf Yu Y' u' ul')
    (hf : IsLiftOf Y Y' f fl) (h : f * u = u') : fl * ul = ul' := by
  have hc := isLiftOf_comp_of hul hf
  rw [h] at hc
  exact isLiftOf_unique hpc hc hul'

/-- **A map out of the product of two lifts that vanishes off the product over `𝒪` is determined by its
padding.** -/
theorem liftedMixed_cancel (hpc : IsPlace M sort pc) {V : Matrix (Y.Λ.L × Y'.Λ.L) Ym.Λ.L ℂ}
    (hV : IsProductLift Y Y' Ym (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) V) {Lo : Type} [Fintype Lo] [DecidableEq Lo]
    {Δ Δ' : Matrix Lo (Y.Λ.L × Y'.Λ.L) ℂ} (hΔ : Δ * balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l = Δ)
    (hΔ' : Δ' * balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l = Δ')
    (h : (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ * padProd Y.Λ.φ Y'.Λ.φ = (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ' * padProd Y.Λ.φ Y'.Λ.φ) :
    Δ = Δ' := by
  have e : Δ * V = Δ' * V := by
    refine cancel_phi Ym.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Ym) ?_
    rw [one_kron_mul_split, one_kron_mul_split, Matrix.mul_assoc, Matrix.mul_assoc, productLift_phi_one hV, h]
  rw [← hΔ, ← hΔ', ← hV.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]

/-- **The lift of a homomorphism keeps the Frobenius forms**: if `u'^* m' (f ⊗ 1) = u^* m (1 ⊗ f^*)` then
`u'^♮* m̲' (f^♮ ⊗ 1) = u^♮* m̲ (1 ⊗ f^♮*)`. -/
theorem liftedHom_frob (hpc : IsPlace M sort pc) {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ}
    {U' : Matrix (Y'.Λ.L × Y'.Λ.L) Y'₂.Λ.L ℂ} {V : Matrix (Y.Λ.L × Y'.Λ.L) Ym.Λ.L ℂ}
    {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}
    {m' : Matrix Xo' (Xo' × Xo') ℂ} {ml' : Matrix Y'.Λ.L Y'₂.Λ.L ℂ}
    {u : Matrix Xo Xu ℂ} {ul : Matrix Y.Λ.L Yu.Λ.L ℂ} {u' : Matrix Xo' Xu ℂ} {ul' : Matrix Y'.Λ.L Yu.Λ.L ℂ}
    (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)
    (hU' : IsProductLift Y' Y' Y'₂ (1 : Matrix (Xo' × Xo') (Xo' × Xo') ℂ) U') (hml' : IsLiftOf Y'₂ Y' m' ml')
    (hV : IsProductLift Y Y' Ym (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) V)
    (hul : IsLiftOf Yu Y u ul) (hul' : IsLiftOf Yu Y' u' ul') (hf : IsLiftOf Y Y' f fl)
    (h : u'ᴴ * m' * (f ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) = uᴴ * m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ fᴴ)) :
    ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) =
      ulᴴ * (ml * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ flᴴ) := by
  have hfa := isLiftOf_adjoint hpc hf
  have hua := isLiftOf_adjoint hpc hul
  have hua' := isLiftOf_adjoint hpc hul'
  refine liftedMixed_cancel hpc hV ?_ ?_ ?_
  · have hl := balanceWith_map_left (sort := sort) (rX := Y.Λ.bim.r) (rX' := Y'.Λ.bim.r) (lZ := Y'.Λ.bim.l)
      (A := fl) (fun η => (hf.1 η).2)
    rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, Matrix.mul_assoc ul'ᴴ, liftedProduct_bal hU' hml']
  · have hr := balanceWith_map_right (sort := sort) (rX := Y.Λ.bim.r) (lZ := Y'.Λ.bim.l) (lZ' := Y.Λ.bim.l)
      (A := flᴴ) (fun η => (hfa.1 η).1)
    rw [Matrix.mul_assoc, hr, ← Matrix.mul_assoc, Matrix.mul_assoc ulᴴ, liftedProduct_bal hU hml]
  · have hL : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ul'ᴴ * (ml' * U'ᴴ) * (fl ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ))) *
          padProd Y.Λ.φ Y'.Λ.φ = Yu.Λ.φ * ((u'ᴴ * m' * (f ⊗ₖ (1 : Matrix Xo' Xo' ℂ))) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * padProd Y.Λ.φ Y'.Λ.φ =
          padProd Y'.Λ.φ Y'.Λ.φ * ((f ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
        rw [padProd_one_kron, padProd_one, ← hf.2.1, padProd_mul_kron, padProd_one']
      rw [one_kron_mul_split (ul'ᴴ * (ml' * U'ᴴ)), one_kron_mul_split ul'ᴴ, Matrix.mul_assoc, e1,
        Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ (ml' * U'ᴴ)), liftedProduct_pad hU' hml',
]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ Y'.Λ.φ, ← hua'.2.1]
      simp only [Matrix.mul_assoc]
      rw [← kron_one_mul_split m' (f ⊗ₖ (1 : Matrix Xo' Xo' ℂ)), ← kron_one_mul_split u'ᴴ]
    have hR : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ulᴴ * (ml * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ flᴴ)) *
          padProd Y.Λ.φ Y'.Λ.φ = Yu.Λ.φ * ((uᴴ * m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ fᴴ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ flᴴ) * padProd Y.Λ.φ Y'.Λ.φ =
          padProd Y.Λ.φ Y.Λ.φ * (((1 : Matrix Xo Xo ℂ) ⊗ₖ fᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
        rw [padProd_one_kron, padProd_one, ← hfa.2.1, padProd_mul_kron, padProd_one']
      rw [one_kron_mul_split (ulᴴ * (ml * Uᴴ)), one_kron_mul_split ulᴴ, Matrix.mul_assoc, e1,
        Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ (ml * Uᴴ)), liftedProduct_pad hU hml,
]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ Y.Λ.φ, ← hua.2.1]
      simp only [Matrix.mul_assoc]
      rw [← kron_one_mul_split m ((1 : Matrix Xo Xo ℂ) ⊗ₖ fᴴ), ← kron_one_mul_split uᴴ]
    rw [hL, hR, h]

end SymPlGH.Paper.Section15Steps
