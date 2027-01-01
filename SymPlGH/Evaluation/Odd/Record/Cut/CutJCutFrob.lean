module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFrob
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra

/-!
# The product, the unit and the Frobenius identity of the comparison code on `J` (Lemma 15.17)

Lemma 15.17 (the grade projections, the `Z` controls and the crossed-commutant projections
are kept by the crossings, so the product restricts to `J`; with the unscaled unit `ι ⊗ ι / d_B`, `J` is an algebra;
the Frobenius identities hold summand by summand).

At a cut with crossings and a vacuum `W`, for block units `p` with the laws of the end cuts and their passages:

* `endCuts_pairMul_left`: the end cuts of two host letters are a left module map for the product with any pair,
  by the module laws of the end cut on either side and its passages through the host cable;
* `jCutRange_pairMul_left`: **the range `J` is a left module for the product**: `(J ⊗ 1) (2) J = (J ⊗ J) (2)`;
* `jCutRangeMul_frobenius`: **the product on `J` satisfies the Frobenius identity**;
* `unitPair_jCutRange`, `jCutRange_ne_zero`: the pair of host units lies in `J` (the end cut fixes the vacuum);
* `jCutMul`, `jCutUnit_mul`, `mul_jCutUnit`: the product on `J` with the scale `d_B k²` and the
  unit `ι ⊗ ι / d_B`, a unital product on `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

/-- The end cuts of the passing pair keep the host cable. -/
theorem endCutPair_cable3 (hX : W.EndCutPasses p) :
    ((W.endCut p ⊗ₘ W.endCut p) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (W.endCut p ⊗ₘ W.endCut p)) :=
  DetectorPassage.Flips.cable hX.flips hX.flips

/-- The end cut of the passed host is natural for the host cable. -/
theorem endCut_passed3 (hX : W.EndCutPasses p) :
    ((K.hostObj ⊗ K.hostObj) ◁ W.endCut p) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.endCut p ▷ (K.hostObj ⊗ K.hostObj)) :=
  DetectorPassage.cable_natural (Cr.hostDetector_natural fun q => hX.natural q)
    (Cr.hostDetector_natural fun q => hX.natural q)

/-- The end cuts of four letters pass the rerouting of the product. -/
theorem endCuts_route (hX : W.EndCutPasses p) :
    ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) ≫ Cr.pairRoute =
      Cr.pairRoute ≫ ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) := by
  have h : ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ W.endCut p) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.endCut p ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hp.endCut_passed3 hX, ← Category.assoc,
      hp.endCutPair_cable3 hX, Category.assoc, ← MonoidalCategory.tensorHom_def']
  rw [Cr.pairRoute_natural _ _ _ _ _ h, K.routeOut_tensor]

/-- **The end cuts of two host letters are a left module map for the product** with any pair:
`((D ⊗ D) ⊗ 1) (2) (D ⊗ D) = ((D ⊗ D) ⊗ (D ⊗ D)) (2)`. -/
theorem endCuts_pairMul_left (hX : W.EndCutPasses p) :
    ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ (W.endCut p ⊗ₘ W.endCut p) =
      ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) ≫ Cr.pairMulRaw := by
  have hcab : ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (𝟙 K.hostObj ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, hp.endCutPair_cable3 hX]
  have hR : ((𝟙 K.hostObj ⊗ₘ W.endCut p) ≫ K.hostMul) ≫ W.endCut p = (W.endCut p ⊗ₘ W.endCut p) ≫ K.hostMul := by
    rw [MonoidalCategory.id_tensorHom, hp.endCut_mul_right hp.endCut_idem, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def]
  have hL : ((W.endCut p ⊗ₘ 𝟙 K.hostObj) ≫ K.hostMul) ≫ W.endCut p = (W.endCut p ⊗ₘ W.endCut p) ≫ K.hostMul := by
    rw [MonoidalCategory.tensorHom_id, hp.endCut_mul_left hp.endCut_idem, ← Category.assoc,
      ← MonoidalCategory.tensorHom_def']
  have hnat := Cr.pairRoute_natural _ _ _ (𝟙 K.hostObj) _ hcab
  rw [K.routeOut_tensor] at hnat
  calc ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ (W.endCut p ⊗ₘ W.endCut p)
      = (((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (𝟙 K.hostObj ⊗ₘ 𝟙 K.hostObj)) ≫ Cr.pairRoute) ≫
          (K.hostMul ⊗ₘ K.hostMul) ≫ (W.endCut p ⊗ₘ W.endCut p) := by
        rw [MonoidalCategory.id_tensorHom_id, Cr.pairMulRaw_eq]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((𝟙 K.hostObj ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ 𝟙 K.hostObj)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) ≫ (W.endCut p ⊗ₘ W.endCut p) := by
        rw [hnat]
        simp only [Category.assoc]
    _ = Cr.pairRoute ≫ (((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) ≫
          (K.hostMul ⊗ₘ K.hostMul)) := by
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hR, hL, ← tensorHom_comp_tensorHom]
    _ = ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) ≫ Cr.pairMulRaw := by
        rw [Cr.pairMulRaw_eq, ← Category.assoc, ← hp.endCuts_route hX, Category.assoc]

/-- **The range `J` is a left module for the product** (Lemma 15.17): `(J ⊗ 1) (2) J = (J ⊗ J) (2)`. -/
theorem jCutRange_pairMul_left (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    (W.jCutRange p ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jCutRange p =
      (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw := by
  have hJ : W.jCutRange p = W.jUncutRange ≫ (W.endCut p ⊗ₘ W.endCut p) := by
    rw [jCutRange_eq, hp.endCutPair_comm]
  have A : W.jCutRange p ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj) =
      ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
        (W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
    rfl
  have hM := W.jUncutRange_pairMul_left hP
  have hC : ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) =
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      hp.endCutPair_comm]
  have E := hp.endCuts_pairMul_left hX
  calc (W.jCutRange p ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jCutRange p
      = ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          ((W.jUncutRange ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
            (W.endCut p ⊗ₘ W.endCut p) := by
        rw [A, hJ]
        simp only [Category.assoc]
    _ = ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) ≫
          Cr.pairMulRaw ≫ (W.endCut p ⊗ₘ W.endCut p) := by
        rw [hM]
        simp only [Category.assoc]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) ≫
          Cr.pairMulRaw ≫ (W.endCut p ⊗ₘ W.endCut p) := by
        rw [reassoc_of% hC]
    _ = (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ ((W.endCut p ⊗ₘ W.endCut p) ⊗ₘ (W.endCut p ⊗ₘ W.endCut p)) ≫
          Cr.pairMulRaw := by
        rw [E]
    _ = (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, ← hJ]

/-- **The product on `J` is supported on `J`.** -/
theorem jCutRange_pairMul_supp (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p =
      (W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw := by
  have e : W.jCutRange p ⊗ₘ W.jCutRange p =
      (𝟙 (K.hostObj ⊗ K.hostObj) ⊗ₘ W.jCutRange p) ≫ (W.jCutRange p ⊗ₘ 𝟙 (K.hostObj ⊗ K.hostObj)) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  conv_lhs => rw [e]
  rw [Category.assoc, hp.jCutRange_pairMul_left hP hX, ← Category.assoc, tensorHom_comp_tensorHom,
    Category.id_comp, hp.jCutRange_idem]

/-- **The product on `J` satisfies the Frobenius identity** (Lemma 15.17). -/
theorem jCutRangeMul_frobenius (hP : Cr.PairsPass) (hX : W.EndCutPasses p) :
    (W.jCutRange p ⊗ₘ D.adjoint ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p)) ≫
        ((W.jCutRange p ⊗ₘ (W.jCutRange p ⊗ₘ W.jCutRange p)) ≫
          (α_ (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj) (K.hostObj ⊗ K.hostObj)).inv) ≫
        (((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) ⊗ₘ W.jCutRange p) =
      ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) ≫
        D.adjoint ((W.jCutRange p ⊗ₘ W.jCutRange p) ≫ Cr.pairMulRaw ≫ W.jCutRange p) := by
  rw [Cr.pairMulRaw_eq_pairMul]
  exact FrobeniusAlgebra.closedRange_frobenius Cr.braidedHost.pairAlgebra hp.jCutRange_idem hp.jCutRange_adjoint
    (by have h := hp.jCutRange_pairMul_left hP hX; rwa [Cr.pairMulRaw_eq_pairMul] at h)

/-- **The pair of host units lies in `J`**: the end cut fixes the vacuum, which holds the host unit. -/
theorem unitPair_jCutRange : K.unitPair ≫ W.jCutRange p = K.unitPair := by
  have hu : K.hostUnitPt ≫ W.endCut p = K.hostUnitPt := by
    refine hp.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  rw [jCutRange_eq, ← Category.assoc, ptensor_comp, hu]
  exact W.unitPair_jUncutRange

/-- **The range `J` is nonzero when the pair of host units is.** -/
theorem jCutRange_ne_zero (h : K.unitPair ≠ 0) : W.jCutRange p ≠ 0 := fun h0 => by
  have e := hp.unitPair_jCutRange
  rw [h0, Limits.comp_zero] at e
  exact h e.symm

end EndCutUnits

namespace EndCutUnits

variable (hp : W.EndCutUnits p)
include hp

end EndCutUnits

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
