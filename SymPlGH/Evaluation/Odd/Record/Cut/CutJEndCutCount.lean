module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPassMaps

/-!
# The end cut through the passage closed against the host cup (Lemma 15.17)

Lemma 15.17 (the vacuum, its special product and the loop projection), Lemma 15.17 (the
end cut of the comparison code), Lemma 15.17.

At a vacuum centre of a fine cut, the end cut through the passage at the scale `k² d_B` is `d_B k² m(e ⊗ L)m^*`
(`endCutPass_product`), the vacuum contraction `k² m(1 ⊗ e)m^* = 1` holds (`vacuum_contraction`, from
`cup_vac_one`), and closing the three strands (`triple_close`) gives `w(D) = d_B w(L)` with `w(X) = m(1 ⊗ X)m^*u`
(`endCutPass_close`). The raw Gram `ρ` of the cut range gives `w(L) = d_B k² ρ u` (`loop_close_of_cutGram`, from the
partial trace of the cut range and `cutSupport_mul_self`), so `w(D) = d_B (n / (d_B k²)) u` with `n = (d_B k²)² ρ`
(`endCutPass_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_tensorHom)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The end cut through the passage as a scaled product. -/
theorem endCutPass_product :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) =
    ((W.V.dB : ℂ) * (W.k : ℂ)^2) •
      (D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) := by
  have he : W.whole.descentH = (((Real.sqrt W.V.dB : ℝ) : ℂ) * (W.k : ℂ)) •
      ((W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) := by
    rw [W.whole.descentH_eq]
    change _ • ((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 _)) = _
    rw [cutLeft, Linear.comp_smul, smul_smul, tensorHom_id, ← Category.assoc, ← tensorHom_def']
  rw [W.endCutPass_eq_zMatchH, ← W.whole.descentH_coiso, he, map_smulₛₗ, map_mul, W.conj_k,
    Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul, smul_smul, D.adjoint_comp,
    adjoint_tensorHom', W.vac_adjoint, W.whole.adjoint_loopProjH, Category.assoc,
    ← Category.assoc (W.V.e ⊗ₘ W.whole.loopProjH), tensorHom_comp_tensorHom,
    W.vac_idem, W.whole.loopProjH_idem, mul_mul_mul_comm, ← pow_two, ← Complex.ofReal_pow,
    Real.sq_sqrt W.V.dB_pos.le, pow_two]

/-- The host cup closed on the vacuum is the scaled unit point. -/
theorem cup_vac_one :
    ((W.k : ℂ) ^ 2) • (K.hostCup ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul) = K.hostUnitPt := by
  have hh : ((W.k : ℂ)) • ((W.V.unit ≫ D.adjoint W.V.mul) ≫ W.V.mul) = K.hostUnitPt := by
    rw [Category.assoc, W.V.special, W.V.unit_supp, W.unit_eq, smul_smul, W.k_mul, one_smul]
  have hcup : W.V.unit ≫ D.adjoint W.V.mul = K.hostCup ≫ (W.V.e ⊗ₘ W.V.e) := by
    rw [W.vacCup_eq, ← Category.assoc]
    rfl
  have h1 : K.hostCup ≫ (K.hostObj ◁ W.V.e) = K.hostCup ≫ (W.V.e ⊗ₘ W.V.e) := W.cup_vac_right
  rw [hcup, W.vac_mul_eq, Linear.comp_smul, smul_smul, ← pow_two, Category.assoc,
    ← Category.assoc (W.V.e ⊗ₘ W.V.e), tensorHom_comp_tensorHom, W.vac_idem] at hh
  rwa [← Category.assoc, h1, Category.assoc]

/-- The contraction of the host multiplication on the vacuum is the scaled identity. -/
theorem vacuum_contraction :
    (W.k : ℂ)^2 • (D.adjoint K.hostMul ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul) = 𝟙 K.hostObj := by
  have hc : (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostCup) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) = D.adjoint K.hostMul :=
    Cr.hostMul_adjoint_right
  have he : (K.hostMul ▷ K.hostObj) ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul =
      ((K.hostObj ⊗ K.hostObj) ◁ W.V.e) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) ≫ K.hostMul := by
    rw [← tensorHom_def_assoc, tensorHom_def', Category.assoc, Cr.hostMul_assoc]
  have hu : (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) ≫ K.hostMul = 𝟙 _ := Cr.hostMul_unit
  rw [← W.cup_vac_one, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc] at hu
  rw [← hc, Category.assoc, Category.assoc, Category.assoc, he, ← associator_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc]
  exact hu

include Cr in
/-- Closing three maps against the host cup. -/
theorem triple_close (P L : K.hostObj ⟶ K.hostObj) :
    K.hostCup ≫ (K.hostObj ◁ (D.adjoint K.hostMul ≫ (P ⊗ₘ L) ≫ K.hostMul)) ≫ K.hostMul =
    K.hostCup ≫ ((D.adjoint K.hostMul ≫ (K.hostObj ◁ P) ≫ K.hostMul) ⊗ₘ L) ≫ K.hostMul := by
  have hco : K.hostCup ≫ (K.hostObj ◁ D.adjoint K.hostMul) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv =
      K.hostCup ≫ (D.adjoint K.hostMul ▷ K.hostObj) := by
    have he := congrArg D.adjoint Cr.hostMul_assoc
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
      D.adjoint_associator] at he
    have hc : K.hostCup = K.hostUnitPt ≫ D.adjoint K.hostMul := rfl
    rw [Category.assoc] at he
    rw [hc, Category.assoc K.hostUnitPt, Category.assoc K.hostUnitPt, he]
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, Cr.hostMul_assoc',
    ← id_tensorHom K.hostObj (P ⊗ₘ L), associator_inv_naturality_assoc, id_tensorHom]
  rw [reassoc_of% hco]
  rw [← tensorHom_id, ← tensorHom_id K.hostMul, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc]

/-- The end cut through the passage closed against the host cup. -/
theorem endCutPass_close :
    K.hostCup ≫ (K.hostObj ◁ W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) ≫ K.hostMul =
      (W.V.dB : ℂ) • (K.hostCup ≫ (K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul) := by
  have scale (f : K.hostObj ⟶ K.hostObj) :
      (W.k : ℂ)^2 • (K.hostCup ≫ (f ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) =
      K.hostCup ≫ (((W.k : ℂ)^2 • f) ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.smul_comp, Linear.comp_smul]
  rw [W.endCutPass_product, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    triple_close (Cr := Cr), mul_smul, scale,
    W.vacuum_contraction, id_tensorHom]

/-- The closed loop from the cut Gram. -/
theorem loop_close_of_cutGram (hZ : W.CentreFacts) (hP : Cr.PairsPass) {ρ : ℂ}
    {Dw : K.hostObj ⟶ K.hostObj} (hm : W.EndCutMaps Dw)
    (hkeep : Dw ≫ W.whole.loopProjH = W.whole.loopProjH)
    (hgram : D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw) :
    ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2)⁻¹ •
      (K.hostCup ≫ (K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul) = ρ • K.hostUnitPt := by
  have hp (x : 𝟙_ C ⟶ K.hostObj) : ptensor x x ≫ K.hostMul = x ≫ stateRMul K.hostMul x := by
    unfold stateRMul ptensor
    rw [Category.assoc, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, unitors_inv_equal]
  have hu : K.unitPair ≫ K.hostMul = K.hostUnitPt := by
    rw [CutStrands.unitPair, hp]
    change K.hostUnitPt ≫ ((ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) ≫ K.hostMul) = _
    rw [show (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) ≫ K.hostMul = 𝟙 _ from Cr.hostMul_unit,
      Category.comp_id]
  have he := hm.jCutRange_partialTrace_of_gram hP hgram
  rw [hm.jCutRange_partialTrace_sum] at he
  have ht := congrArg (· ≫ K.hostMul) he
  rw [Linear.smul_comp, hu] at ht
  simp only [Preadditive.sum_comp, hp, hm.cutSupport_mul_self hZ] at ht
  have hsum : ∑ g, W.loopCutW Dw g = W.whole.loopProjH := by
    unfold loopCutW
    rw [← Preadditive.comp_sum, W.sum_piece_loopProjH, hkeep]
  rw [← hsum, CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [hm.hostCup_loopCut_right, Finset.smul_sum]
  exact ht

/-- The end cut through the passage keeps the whole loop. -/
theorem endCutPass_keeps_whole_loop :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) ≫ W.whole.loopProjH = W.whole.loopProjH := by
  rw [W.endCutPass_eq_zMatchH, W.whole.zMatchH_loopProjH]

/-- The count of the end cut through the passage. -/
theorem endCutPass_count (hZ : W.CentreFacts) (hP : Cr.PairsPass)
    {Dw : K.hostObj ⟶ K.hostObj} (hm : W.EndCutMaps Dw)
    (hd : Dw = W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) {ρ n : ℂ}
    (hn : ((W.V.dB : ℂ) * (W.k : ℂ)^2)^2 * ρ = n)
    (hgram : D.adjoint ((W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw) ≫
      (W.jCutRangeW Dw ⊗ₘ W.jCutRangeW Dw) ≫ Cr.pairMulRaw ≫ W.jCutRangeW Dw = ρ • W.jCutRangeW Dw) :
    K.hostCup ≫ (K.hostObj ◁ Dw) ≫ K.hostMul =
      ((W.V.dB : ℂ) * (n / ((W.V.dB : ℂ) * (W.k : ℂ)^2))) • K.hostUnitPt := by
  subst Dw
  have hc := W.loop_close_of_cutGram hZ hP hm W.endCutPass_keeps_whole_loop hgram
  have hnz : (W.V.dB : ℂ) * (W.k : ℂ)^2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne') (pow_ne_zero _ W.k_ne_zero)
  have hh := congrArg (((W.V.dB : ℂ) * (W.k : ℂ)^2) • ·) hc
  rw [smul_inv_smul₀ hnz, smul_smul] at hh
  rw [W.endCutPass_close, hh, smul_smul, ← hn, pow_two ((W.V.dB : ℂ) * _), mul_assoc ((W.V.dB : ℂ) * (W.k : ℂ)^2) _ ρ,
    mul_div_cancel_left₀ _ hnz]

end CutVacuumCentre
end SymPlGH.Evaluation.Odd.Fine
