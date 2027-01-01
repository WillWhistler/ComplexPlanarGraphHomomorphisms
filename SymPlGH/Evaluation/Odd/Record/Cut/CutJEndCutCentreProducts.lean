module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutMaps
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProduct
public import SymPlGH.Evaluation.Odd.Chains.PairTwistLegs

/-!
# The two unit cuts and the two centre products on the end cut maps (Lemma 15.17)

Lemma 15.17 (the range J of the end cuts), Lemma 15.17.

On the end cut maps of a cut vacuum centre, with `Pz` the grade-zero loop cut of the host: the cut range fixes the
first and the second unit leg on the centre (`first_unit_cut`, `second_unit_cut`), the crossed host product is the
product on the centre pair (`centre_pair_crossed`), and both legs carry the centre product to the cut pair product
(`first_cut_product`, `second_cut_product`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine.CutVacuumCentre.EndCutMaps

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}
  {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {Dw : K.hostObj ⟶ K.hostObj} (hm : W.EndCutMaps Dw)

attribute [local instance] StrandComponent.positionGroup
local notation "Jc" => W.jCutRangeW Dw
local notation "Pz" => W.loopCutW Dw 0
local notation "d₁" => firstLegIn K.hostObj K.hostUnitPt
local notation "d₂" => secondLegIn K.hostObj K.hostUnitPt
local notation "pμ" => (Jc ⊗ₘ Jc) ≫ Cr.pairMulRaw ≫ Jc
local notation "zμ" => (Pz ⊗ₘ Pz) ≫ K.hostMul ≫ Pz
include hm

/-- The first unit cut: `d₁ Jc = Pz d₁`. -/
theorem first_unit_cut : d₁ ≫ Jc = Pz ≫ d₁ := by
  rw [hm.jCutRange_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [firstLegIn, neg_zero, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, hm.hostUnit_loopCut, ite_eq_left rfl, MonoidalCategory.tensorHom_def,
      id_tensorHom, ← rightUnitor_inv_naturality_assoc]
  · intro a _ ha
    rw [firstLegIn, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      hm.hostUnit_loopCut, ite_eq_right (neg_ne_zero.mpr ha), MonoidalPreadditive.tensor_zero,
      Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ 0) h

/-- The second unit cut: `d₂ Jc = Pz d₂`. -/
theorem second_unit_cut : d₂ ≫ Jc = Pz ≫ d₂ := by
  rw [hm.jCutRange_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [secondLegIn, neg_zero, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, hm.hostUnit_loopCut, ite_eq_left rfl, MonoidalCategory.tensorHom_def',
      tensorHom_id, ← leftUnitor_inv_naturality_assoc]
  · intro a _ ha
    rw [secondLegIn, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      hm.hostUnit_loopCut, ite_eq_right ha, MonoidalPreadditive.zero_tensor, Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ 0) h

/-- The host multiplication on the centre pair absorbs the host cable. -/
theorem centre_pair_crossed :
    (Pz ⊗ₘ Pz) ≫ Cr.hostCable ≫ K.hostMul = (Pz ⊗ₘ Pz) ≫ K.hostMul := by
  have e : Pz ≫ W.V.e = Pz := by rw [W.e_proj_zero, hm.loopCut_proj]
  have h := congrArg (fun k => (Pz ⊗ₘ Pz) ≫ k) (W.piece_crossed 0).symm
  simp only [← Category.assoc, tensorHom_comp_tensorHom, e, hm.loopCut_piece] at h
  simpa only [Category.assoc] using h

/-- The first centre product on the end cut maps. -/
theorem first_cut_product :
    ((Pz ≫ d₁) ⊗ₘ (Pz ≫ d₁)) ≫ pμ = zμ ≫ Pz ≫ d₁ := by
  refine cut_leg_mul Pz d₁ Pz Jc zμ (Cr.hostCable ≫ K.hostMul) Cr.pairMulRaw
    (hm.loopCut_idem 0) hm.first_unit_cut ?_ ?_
  · rw [Cr.pairMulRaw_eq_pairMul]
    exact Cr.braidedHost.first_leg_pairMul
  · rw [← Category.assoc (Pz ⊗ₘ Pz), hm.centre_pair_crossed]
    simp only [Category.assoc, hm.loopCut_idem]

/-- The second centre product on the end cut maps. -/
theorem second_cut_product :
    ((Pz ≫ d₂) ⊗ₘ (Pz ≫ d₂)) ≫ pμ = zμ ≫ Pz ≫ d₂ := by
  refine cut_leg_mul Pz d₂ Pz Jc zμ K.hostMul Cr.pairMulRaw (hm.loopCut_idem 0)
    hm.second_unit_cut ?_ ?_
  · rw [Cr.pairMulRaw_eq_pairMul]
    exact Cr.braidedHost.second_leg_pairMul
  · simp only [Category.assoc, hm.loopCut_idem]

end SymPlGH.Evaluation.Odd.Fine.CutVacuumCentre.EndCutMaps
