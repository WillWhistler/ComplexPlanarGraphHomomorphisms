module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutMaps
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end cut through the passage of the vacuum has the maps of an end cut (Lemma 15.17)

Lemma 15.17 (the module laws of the loop projection,
the cup symmetric for it), Lemma 15.17.

At a cut with crossings and a vacuum `W`, the end cut through the passage of the vacuum with the scale `k² d_B` is the
matched Z controls of the whole host (`endCutPass_eq_zMatchH`), the final projection `V^* V` of the partial isometry
`V = d_B^(1/2) λ (1 ⊗ Λ)`. No point of the vacuum enters:

* `endCutPass_idem`, `endCutPass_adjoint`, `endCutPass_loopProjH`, `endCutPass_hostProj_comm`: a self-adjoint
  idempotent fixing the loop projection on both sides and commuting with the grades;
* `vac_endCutPass`: it fixes the vacuum, the image of the unit under `V`;
* `endCutPass_natural`, `endCutPass_flips`: natural for both strands, passing the host in the passing slot, as the
  Z control is natural and passes the host literally (`zControlH_unitFlip`);
* `RangeBimodule.left_zMatchH`, `zMatchH_right`: a module map for the vacuum on both sides; on the right the
  second leg of the Z control lies in the centre (`zControlH_sepMorW`, from the cup symmetric for the loop projection),
  and the centre passes the vacuum literally (`sepMorW_self_mul`);
* `zMatchH_mul_left`, `zMatchH_mul_right`: a module map over its range on both sides, the range of `V` being the
  vacuum times the loops, or the loops times the vacuum;
* `endCutPass_maps`, `FineCut.vacuum_endCutPass_maps`: **the maps of an end cut** (`EndCutMaps`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### The descent map is a module map for the vacuum -/

namespace RangeFrobenius

variable {D : MonoidalDagger C} {H : C} (B : RangeFrobenius D H)

/-- The mirrored Frobenius identity: `(m^* ⊗ 1)(1 ⊗ m) = m^* m`. -/
theorem frobenius' : (D.adjoint B.mul ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.mul) = B.mul ≫ D.adjoint B.mul := by
  have h := congrArg D.adjoint B.frobenius
  have ha : D.adjoint (α_ H H H).inv = (α_ H H H).hom := by rw [← D.adjoint_associator, D.adjoint_adjoint]
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
    D.adjoint_adjoint, ha, Category.assoc] at h
  exact h

/-- **The cup moves an element from the second leg to the first**: `(1 ⊗ a) m^* η` read as `m^*(a)`. -/
theorem cup_mul_left : (λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.mul) =
    D.adjoint B.mul := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, B.frobenius', ← Category.assoc, ← Category.assoc,
    Category.assoc (λ_ H).inv, B.unit_mul, B.proj_adjoint_mul]

/-- **The cup moves an element from the first leg to the second**: `(a ⊗ 1) m^* η` read as `m^*(a)`. -/
theorem cup_mul_right : (ρ_ H).inv ≫ (H ◁ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ H H H).inv ≫ (B.mul ▷ H) =
    D.adjoint B.mul := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, B.frobenius, ← Category.assoc, ← Category.assoc,
    Category.assoc (ρ_ H).inv, B.mul_unit, B.proj_adjoint_mul]

end RangeFrobenius

namespace RangeBimodule

variable {D : MonoidalDagger C} {H : C} {B : RangePassage D H} {Y : C} (X : RangeBimodule B Y)

/-- **The adjoint of the left action is a left module map**: `λ^*(a · y) = (a ⊗ 1) λ^*(y)`. -/
theorem left_adjoint_left :
    X.left ≫ D.adjoint X.left = (H ◁ D.adjoint X.left) ≫ (α_ H H Y).inv ≫ (B.mul ▷ Y) := by
  have hl : (H ◁ X.left) ≫ X.left = (α_ H H Y).inv ≫ (B.mul ▷ Y) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  have hL := B.toRangeFrobenius.cup_mul_left
  have hR := B.toRangeFrobenius.cup_mul_right
  rw [X.left_adjoint]
  calc X.left ≫ (λ_ Y).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ X.left)
      = 𝟙 _ ⊗≫ ((B.unit ≫ D.adjoint B.mul) ▷ (H ⊗ Y)) ⊗≫ (H ◁ ((H ◁ X.left) ≫ X.left)) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (((λ_ H).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ B.mul)) ▷ Y) ⊗≫
          (H ◁ X.left) := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ (((ρ_ H).inv ≫ (H ◁ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ H H H).inv ≫ (B.mul ▷ H)) ▷ Y) ⊗≫
          (H ◁ X.left) := by
        rw [hL, hR]
    _ = 𝟙 _ ⊗≫ (H ◁ ((B.unit ≫ D.adjoint B.mul) ▷ Y)) ⊗≫ ((B.mul ▷ (H ⊗ Y)) ≫ (H ◁ X.left)) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (H ◁ ((B.unit ≫ D.adjoint B.mul) ▷ Y)) ⊗≫ (((H ⊗ H) ◁ X.left) ≫ (B.mul ▷ Y)) := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = (H ◁ ((λ_ Y).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ X.left))) ≫
          (α_ H H Y).inv ≫ (B.mul ▷ Y) := by
        monoidal

end RangeBimodule

namespace RangeBimodule

variable {D : MonoidalDagger C} {H : C} {B : RangeCentre D H} {Y : C} (X : RangeBimodule B.toRangePassage Y)

/-- **The descent map is a left module map**: `V(a · (b ⊗ ℓ)) = a · V(b ⊗ ℓ)`. -/
theorem left_descentH :
    (H ◁ X.descentH) ≫ X.left = (α_ H H Y).inv ≫ (B.mul ▷ Y) ≫ X.descentH := by
  have hl : (H ◁ X.left) ≫ X.left = (α_ H H Y).inv ≫ (B.mul ▷ Y) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  rw [X.descentH_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
  congr 1
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.whisker_exchange_assoc]

/-- **The adjoint of the descent map is a left module map.** -/
theorem left_adjoint_descentH :
    X.left ≫ D.adjoint X.descentH = (H ◁ D.adjoint X.descentH) ≫ (α_ H H Y).inv ≫ (B.mul ▷ Y) := by
  have hd : D.adjoint X.descentH = ((Real.sqrt B.dB : ℝ) : ℂ) • (D.adjoint X.left ≫ (H ◁ X.loopProjH)) := by
    rw [X.descentH_eq, map_smulₛₗ, D.adjoint_comp, D.adjoint_whiskerLeft, X.adjoint_loopProjH, Complex.conj_ofReal]
  rw [hd, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  congr 1
  rw [← Category.assoc, X.left_adjoint_left, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange]

/-- **The matched Z controls are a left module map for the vacuum**: `D(a · y) = a · D(y)`. -/
theorem left_zMatchH : (H ◁ X.zMatchH) ≫ X.left = X.left ≫ X.zMatchH := by
  rw [← X.descentH_coiso, MonoidalCategory.whiskerLeft_comp, Category.assoc, X.left_descentH,
    ← Category.assoc X.left, X.left_adjoint_descentH]
  simp only [Category.assoc]

end RangeBimodule

section KaroubiCrossed

open Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **The range of the centre projection is crossed-central**: `(1 ⊗ Z) m = (1 ⊗ Z) s m`. -/
theorem crossed_sepMorW : (H ◁ sepMorW D B.mul B.unit B.self) ≫ B.mul =
    (H ◁ sepMorW D B.mul B.unit B.self) ≫ B.self ≫ B.mul := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.toVacuumPassage.regular.loopProj_crossed
  rw [VacuumPassage.regular_loopProj] at h
  change (B.e ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul =
    (B.e ⊗ₘ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.self ≫ B.mul at h
  rw [B.und_sepMorW] at h
  have h2 : (B.e ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul =
      (B.e ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.self ≫ B.mul := h
  rwa [B.e_tensor_mul, ← Category.assoc, B.e_tensor_self, Category.assoc] at h2

end RangePassage

end KaroubiCrossed

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_id natural_associator natural_tensorHom
  natural_whiskerLeft natural_whiskerRight natural_smul natural_adjoint natural_leftUnitor_inv)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup


namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The crossed projection of the whole host with a cup `t`, written out: `x ↦ t₁ · κ(t₂ ⊗ x)`. -/
theorem whole_crossH (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) : W.whole.crossH t =
    (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]

/-- **The Z control of the vacuum is the controlled cup with the scale `d_B`.** -/
theorem zControlH_eq : W.V.zControlH = W.cutCup (W.V.dB : ℂ) := by
  have e1 : (W.V.e ⊗ₘ W.V.e) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) =
      (W.V.e ≫ W.whole.loopProjH) ⊗ₘ W.V.e := by
    rw [W.vac_loopProjH, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  unfold RangeCentre.zControlH cutCup
  rw [W.vacCup_eq]
  simp only [Category.assoc]
  rw [e1]

/-- The first leg of the controlled cup lies in the vacuum. -/
theorem cutCup_vac (s : ℂ) : W.cutCup s ≫ (W.V.e ▷ K.hostObj) = W.cutCup s := by
  have h : (W.V.e ≫ W.whole.loopProjH) ≫ W.V.e = W.V.e ≫ W.whole.loopProjH := by
    rw [W.vac_loopProjH, Category.assoc, W.V.sepMorW_proj]
  unfold cutCup
  rw [Linear.smul_comp]
  simp only [Category.assoc]
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, h]

/-- **The end cut through the passage with the scale `k² d_B` is the matched Z controls of the whole host**
(Lemma 15.17): `x ↦ t₁ κ(t₂, x)` for the controlled cup `t = d_B (Z ⊗ 1) m^* η`. -/
theorem endCutPass_eq_zMatchH : W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) = W.whole.zMatchH := by
  set X0 : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
    K.hostUnitPt ≫ D.adjoint K.hostMul ≫ ((W.V.e ≫ W.whole.loopProjH) ⊗ₘ W.V.e) with hX0
  have hcup : ∀ s : ℂ, W.cutCup s = s • X0 := fun s => rfl
  have hX0e : X0 ≫ (W.V.e ▷ K.hostObj) = X0 := by
    have h := W.cutCup_vac 1
    rw [hcup, one_smul] at h
    exact h
  have hpe : W.cutPass (𝟙 K.hostObj) ≫ (K.hostObj ◁ W.V.e) = W.cutPass (𝟙 K.hostObj) :=
    W.whole.pass_whiskerLeft
  have key : (λ_ K.hostObj).inv ≫ (X0 ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ W.cutPass (𝟙 K.hostObj)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫
      K.hostMul =
      (λ_ K.hostObj).inv ≫ (X0 ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul)) ≫ (W.V.e ▷ K.hostObj) ≫
      K.hostMul := by
    rw [Cr.hostMul_assoc, Iso.inv_hom_id_assoc, reassoc_of% hpe,
      MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.associator_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hX0e, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [RangeBimodule.zMatchH_eq, W.whole_crossH, W.zControlH_eq]
  unfold endCutPass cutRight cutLeft
  rw [hcup, hcup, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [key]
  congr 1
  ring

/-! #### The laws of the matched projection -/

/-- **The end cut through the passage is idempotent.** -/
theorem endCutPass_idem :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) ≫ W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) =
      W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) := by
  rw [W.endCutPass_eq_zMatchH]
  exact W.whole.zMatchH_idem

/-- **The end cut through the passage is self-adjoint.** -/
theorem endCutPass_adjoint :
    D.adjoint (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) = W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) := by
  rw [W.endCutPass_eq_zMatchH]
  exact W.whole.adjoint_zMatchH

/-- **The end cut through the passage commutes with the loop projection of the whole host**: both composites are the
loop projection. -/
theorem endCutPass_loopProjH :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) ≫ W.whole.loopProjH =
      W.whole.loopProjH ≫ W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) := by
  rw [W.endCutPass_eq_zMatchH, W.whole.zMatchH_loopProjH, W.whole.loopProjH_zMatchH]

/-- **The end cut through the passage fixes the vacuum**: the vacuum is the image of the unit under the partial
isometry `V`, whose final projection is the end cut. -/
theorem vac_endCutPass : W.V.e ≫ W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) = W.V.e := by
  set u0 : K.hostObj ⟶ K.hostObj ⊗ K.hostObj := (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) with hu0
  have hΛ : u0 ≫ (K.hostObj ◁ W.whole.loopProjH) = u0 := by
    rw [hu0, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, W.hostUnit_loopProjH]
  have hL : u0 ≫ W.cutLeft (𝟙 K.hostObj) = (W.k : ℂ) • W.V.e := by
    have h1 : (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) ≫ (W.V.e ⊗ₘ 𝟙 K.hostObj) =
        W.V.e ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ K.hostUnitPt) := by
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.whisker_exchange,
        ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    unfold cutLeft
    rw [hu0, Linear.comp_smul, Category.assoc, reassoc_of% h1, Cr.hostMul_unit, Category.comp_id]
  have hV : u0 ≫ W.whole.descentH = (((Real.sqrt W.V.dB : ℝ) : ℂ) * (W.k : ℂ)) • W.V.e := by
    rw [RangeBimodule.descentH_eq, Linear.comp_smul]
    change ((Real.sqrt W.V.dB : ℝ) : ℂ) • (u0 ≫ (K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) = _
    rw [reassoc_of% hΛ, hL, smul_smul]
  have hc : (((Real.sqrt W.V.dB : ℝ) : ℂ) * (W.k : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr W.V.dB_pos).ne') W.k_ne_zero
  have he : W.V.e = (((Real.sqrt W.V.dB : ℝ) : ℂ) * (W.k : ℂ))⁻¹ • (u0 ≫ W.whole.descentH) := by
    rw [hV, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [W.endCutPass_eq_zMatchH]
  conv_lhs => rw [he]
  rw [Linear.smul_comp, Category.assoc, W.whole.descentH_zMatchH, ← he]

/-- **The crossed projection of the whole host with any cup commutes with every cut.** -/
theorem whole_crossH_comm {Q : K.hostObj ⟶ K.hostObj} (hQ : W.HostCut Q) (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) :
    W.whole.crossH t ≫ Q = Q ≫ W.whole.crossH t := by
  have hX : (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ≫ Q =
      (K.hostObj ◁ Q) ≫ W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) := by
    rw [Category.assoc, W.cutRight_id_comp hQ, ← W.whiskerRight_cutRight_id Q,
      ← Category.assoc (W.cutPass _), W.cutPass_id_comp hQ, Category.assoc]
  rw [W.whole_crossH]
  calc ((λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)) ≫ Q
      = (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ≫ Q)) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.whiskerLeft_comp K.hostObj
          (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) Q]
        simp only [Category.assoc]
        rw [W.cutLeft_id_comp hQ, W.whiskerLeft_cutLeft_id Q]
    _ = (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (K.hostObj ◁ Q)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [hX, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = Q ≫ (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc]

/-- **The end cut through the passage commutes with the grades.** -/
theorem endCutPass_hostProj_comm (g : K.KR.ι × K.KL.ι) :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) ≫ K.hostProj g =
      K.hostProj g ≫ W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) := by
  rw [W.endCutPass_eq_zMatchH, RangeBimodule.zMatchH_eq]
  exact W.whole_crossH_comm (W.hostCut_proj g) _

/-! #### Naturality and passage of the matched projection -/

/-- The self-passage of the vacuum is natural for both strands. -/
theorem natural_self (p : Bool) : (Cr.Xs p).Natural W.V.self := by
  rw [W.self_eq_in]
  exact natural_comp (natural_tensorHom (W.natural_e p) (W.natural_e p)) (Cr.strand_natural_cablePass p K.hostObj)

/-- **The centre projection of the vacuum is natural for both strands.** -/
theorem natural_sepMorW (p : Bool) : (Cr.Xs p).Natural (sepMorW D W.V.mul W.V.unit W.V.self) := by
  unfold sepMorW
  exact natural_comp (natural_leftUnitor_inv _) (natural_comp
    (natural_whiskerRight (natural_comp (W.natural_unit p) (natural_adjoint (W.natural_mul p))) _)
    (natural_comp (natural_associator _ _ _) (natural_comp
      (natural_whiskerLeft _ (natural_comp (W.natural_self p) (W.natural_mul p))) (W.natural_mul p))))

/-- **The Z control is natural for both strands.** -/
theorem natural_zControlH (p : Bool) : (Cr.Xs p).Natural W.V.zControlH := by
  unfold RangeCentre.zControlH
  exact natural_smul _ (natural_comp (natural_comp (W.natural_unit p) (natural_adjoint (W.natural_mul p)))
    (natural_whiskerRight (W.natural_sepMorW p) _))

/-- **The crossed projection of the whole host with a natural cup is natural for both strands.** -/
theorem natural_whole_crossH {t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj} (p : Bool) (ht : (Cr.Xs p).Natural t) :
    (Cr.Xs p).Natural (W.whole.crossH t) := by
  have hcp : (Cr.Xs p).Natural (W.cutPass (𝟙 K.hostObj)) :=
    natural_comp (natural_tensorHom (W.natural_e p) (natural_id _)) (Cr.strand_natural_cablePass p K.hostObj)
  have hcr : (Cr.Xs p).Natural (W.cutRight (𝟙 K.hostObj)) :=
    natural_smul _ (natural_comp (natural_tensorHom (natural_id _) (W.natural_e p)) (Cr.strand_natural_hostMul p))
  have hcl : (Cr.Xs p).Natural (W.cutLeft (𝟙 K.hostObj)) :=
    natural_smul _ (natural_comp (natural_tensorHom (W.natural_e p) (natural_id _)) (Cr.strand_natural_hostMul p))
  rw [W.whole_crossH]
  exact natural_comp (natural_leftUnitor_inv _) (natural_comp (natural_whiskerRight ht _)
    (natural_comp (natural_associator _ _ _) (natural_comp (natural_whiskerLeft _ (natural_comp hcp hcr)) hcl)))

/-- **The end cut through the passage is natural for both strands.** -/
theorem endCutPass_natural (p : Bool) : (Cr.Xs p).Natural (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) := by
  rw [W.endCutPass_eq_zMatchH, RangeBimodule.zMatchH_eq]
  exact W.natural_whole_crossH p (W.natural_zControlH p)

/-- The host cable passes the host cable in the passing slot (the braid relation). -/
theorem hostCable_cableFlips : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostCable K.hostObj := by
  show (Cr.hostCable ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ Cr.hostCable)
  have h := Cr.hostCable_braid
  simp only [CutCrossingsCore.hostCable3, Category.assoc] at h ⊢
  exact h

/-- The self-passage of the vacuum passes the host in the passing slot. -/
theorem self_flips : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) W.V.self K.hostObj := by
  rw [W.self_eq_in]
  exact (W.vac_flips.cable W.vac_flips).comp (hostCable_cableFlips (Cr := Cr))

/-- The product of the vacuum passes the host in the passing slot. -/
theorem mul_flips : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
    W.V.mul K.hostObj := by
  have hM : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      K.hostMul K.hostObj := Cr.hostMul_mulFlip K.hostObj
  rw [W.mul_eq]
  exact ((W.vac_flips.cable W.vac_flips).comp (hM.comp W.vac_flips)).smul _

/-- **The centre projection of the vacuum passes the host in the passing slot.** -/
theorem sepMorW_flips :
    DetectorPassage.Flips Cr.hostDetector Cr.hostDetector (sepMorW D W.V.mul W.V.unit W.V.self) K.hostObj := by
  have hId := DetectorPassage.Flips.id Cr.hostDetector K.hostObj
  have hX : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)) (DetectorPassage.cable Cr.hostDetector
      Cr.hostDetector) (K.hostObj ◁ (W.V.self ≫ W.V.mul)) K.hostObj := by
    rw [← MonoidalCategory.id_tensorHom]
    exact hId.cable (W.self_flips.comp W.mul_flips)
  have hf := (DetectorPassage.Flips.associator_hom Cr.hostDetector Cr.hostDetector Cr.hostDetector K.hostObj).comp
    (hX.comp W.mul_flips)
  unfold sepMorW
  exact DetectorPassage.Flips.insertPoint W.cup_unitFlip hf

/-- **The Z control passes the host literally.** -/
theorem zControlH_unitFlip :
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip W.V.zControlH K.hostObj := by
  have hZ2 : ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj)) := by
    have h := DetectorPassage.Flips.cable W.sepMorW_flips (DetectorPassage.Flips.id Cr.hostDetector K.hostObj)
    rw [MonoidalCategory.tensorHom_id] at h
    exact h
  have hc : (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3 =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) := W.cup_unitFlip
  show (λ_ K.hostObj).inv ≫ (W.V.zControlH ▷ K.hostObj) ≫ Cr.hostCable3 =
    (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.V.zControlH)
  unfold RangeCentre.zControlH
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]
  congr 1
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hZ2]
  calc _ = ((λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3) ≫
        (K.hostObj ◁ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj)) := by simp only [Category.assoc]
    _ = _ := by rw [hc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- **The crossed projection of the whole host with a literally passing cup passes the host in the passing slot.** -/
theorem whole_crossH_flips {t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj}
    (ht : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip t K.hostObj) :
    DetectorPassage.Flips Cr.hostDetector Cr.hostDetector (W.whole.crossH t) K.hostObj := by
  have hM : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      K.hostMul K.hostObj := Cr.hostMul_mulFlip K.hostObj
  have hId := DetectorPassage.Flips.id Cr.hostDetector K.hostObj
  have hcp : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) (W.cutPass (𝟙 K.hostObj)) K.hostObj :=
    (W.vac_flips.cable hId).comp (hostCable_cableFlips (Cr := Cr))
  have hcr : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      (W.cutRight (𝟙 K.hostObj)) K.hostObj :=
    ((hId.cable W.vac_flips).comp hM).smul _
  have hcl : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      (W.cutLeft (𝟙 K.hostObj)) K.hostObj :=
    ((W.vac_flips.cable hId).comp hM).smul _
  have hX : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)) (DetectorPassage.cable Cr.hostDetector
      Cr.hostDetector) (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) K.hostObj := by
    rw [← MonoidalCategory.id_tensorHom]
    exact hId.cable (hcp.comp hcr)
  have hf := (DetectorPassage.Flips.associator_hom Cr.hostDetector Cr.hostDetector Cr.hostDetector K.hostObj).comp
    (hX.comp hcl)
  rw [W.whole_crossH]
  exact DetectorPassage.Flips.insertPoint ht hf

/-- **The end cut through the passage passes the host in the passing slot.** -/
theorem endCutPass_flips : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector
    (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) K.hostObj := by
  rw [W.endCutPass_eq_zMatchH, RangeBimodule.zMatchH_eq]
  exact W.whole_crossH_flips W.zControlH_unitFlip

/-- **A literally passing cup in the vacuum passes the host literally**, its two legs passed through the host by the
passage of the whole host. -/
theorem cupT_pass_whole (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj)
    (ht : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip t K.hostObj)
    (hte : t ≫ (W.V.e ⊗ₘ W.V.e) = t) : (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutPass (𝟙 K.hostObj)) ≫
    (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
    (α_ K.hostObj K.hostObj K.hostObj).hom =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ t) := by
  have h0 : (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ Cr.hostCable3 = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ t) := ht
  simp only [CutCrossingsCore.hostCable3] at h0
  rw [W.cutPass_pair W.hostCut_id, ← Category.assoc (t ▷ K.hostObj), whiskerRight_comp_tensor,
    MonoidalCategory.tensorHom_id, hte]
  simpa only [Category.assoc] using h0

/-- A cup passed through the whole map. -/
theorem cupT_pass_whole_map (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj)
    (ht : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip t K.hostObj)
    (hte : t ≫ (W.V.e ⊗ₘ W.V.e) = t) {Z : C} (ℓ : Z ⟶ K.hostObj) :
    (λ_ Z).inv ≫ (t ▷ Z) ≫ (α_ K.hostObj K.hostObj Z).hom ≫
      (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj))) ≫
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom =
    ℓ ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ t) := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← W.cupT_pass_whole t ht hte,
    MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_right_assoc]

/-- **A crossed projection with a literally passing cup in the vacuum is a left module map for the loops**: for `ℓ`
in the range of the loop projection, `D(ℓ x) = ℓ D(x)`. -/
theorem crossH_mul_left (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj)
    (ht : (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip t K.hostObj)
    (hte : t ≫ (W.V.e ⊗ₘ W.V.e) = t) {Z : C} (ℓ : Z ⟶ K.hostObj) (hℓ : ℓ ≫ W.whole.loopProjH = ℓ) :
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.crossH t =
      (Z ◁ W.whole.crossH t) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by
  have hR : (K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) =
      (K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj) := by
    rw [← W.whole_loopProjH_passage, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hℓ]
  have hX := W.whole_loopProjH_crossed
  have hT := W.cupT_pass_whole_map t ht hte ℓ
  rw [W.whole_crossH]
  calc ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ (λ_ K.hostObj).inv ≫
        (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)
      = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom ≫
          (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))))) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫
        K.hostMul := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, W.whiskerLeft_mulLeft_cutPass_cutRight_id ℓ,
          MonoidalCategory.whiskerLeft_comp_assoc, W.whiskerLeft_hostMul_cutLeft_id]
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        ((K.hostObj ⊗ K.hostObj) ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫ K.hostMul := by
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj)) ▷
            K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.cutLeft (𝟙 K.hostObj) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        rw [MonoidalCategory.whisker_exchange_assoc, ← hR]
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) ▷
          (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj) ≫ (W.whole.loopProjH ▷ K.hostObj)) ▷
            K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ K.hostMul := by
        rw [hX]
        monoidal
    _ = (λ_ (Z ⊗ K.hostObj)).inv ≫ (t ▷ (Z ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj (Z ⊗ K.hostObj)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj Z K.hostObj).inv ≫
          (((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj)) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫
        (W.cutPass (𝟙 K.hostObj) ▷ (K.hostObj ⊗ K.hostObj)) ≫
        ((K.hostObj ⊗ K.hostObj) ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫
        K.hostMul := by
        rw [← hR, MonoidalCategory.comp_whiskerRight_assoc (W.cutPass (𝟙 K.hostObj))
            (W.cutRight (𝟙 K.hostObj)),
          ← MonoidalCategory.whisker_exchange_assoc (f := W.cutRight (𝟙 K.hostObj)),
          W.cutRight_id_whiskerRight_hostMul]
    _ = (((λ_ Z).inv ≫ (t ▷ Z) ≫ (α_ K.hostObj K.hostObj Z).hom ≫
          (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ W.cutPass (𝟙 K.hostObj))) ≫
          (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
          (α_ K.hostObj K.hostObj K.hostObj).hom) ▷ K.hostObj) ≫
        (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
        (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
        (K.hostObj ◁ (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)))) ≫
        (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫ K.hostMul := by
        monoidal
    _ = ((ℓ ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ t)) ▷ K.hostObj) ≫
        (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫
        (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
        (K.hostObj ◁ (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)))) ≫
        (K.hostObj ◁ W.cutLeft (𝟙 K.hostObj)) ≫ K.hostMul := by
        rw [hT]
    _ = _ := by
        rw [MonoidalCategory.whisker_exchange_assoc]
        monoidal

/-- The Z control lies on the vacuum in both legs. -/
theorem zControlH_tensor : W.V.zControlH ≫ (W.V.e ⊗ₘ W.V.e) = W.V.zControlH := by
  have h := W.V.zControlH_supp
  change 𝟙 (𝟙_ C) ≫ W.V.zControlH ≫ (W.V.e ⊗ₘ W.V.e) = _ at h
  rwa [Category.id_comp] at h

/-- **The matched Z controls are a left module map for the loops.** -/
theorem zMatchH_mul_loop {Z : C} (ℓ : Z ⟶ K.hostObj) (hℓ : ℓ ≫ W.whole.loopProjH = ℓ) :
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH = (Z ◁ W.whole.zMatchH) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by
  rw [RangeBimodule.zMatchH_eq]
  exact W.crossH_mul_left _ W.zControlH_unitFlip W.zControlH_tensor ℓ hℓ

/-- **The matched Z controls are a left module map over their range** (Lemma 15.17: multiplication on either side by
a block unit preserves loops by the two module laws): `D(ℓ x) = ℓ D(x)` for `ℓ` fixed by `D`. The range of `D` is the
range of `V = d_B^(1/2) λ (1 ⊗ Λ)`; `D` is a module map for the vacuum and for the loops. -/
theorem zMatchH_mul_left {Z : C} {ℓ : Z ⟶ K.hostObj} (hℓ : ℓ ≫ W.whole.zMatchH = ℓ) :
    ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH = (Z ◁ W.whole.zMatchH) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by
  have hcl : (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) ≫ W.cutLeft (𝟙 K.hostObj) := by
    rw [W.whiskerLeft_hostMul_cutLeft_id, Iso.hom_inv_id_assoc]
  have hLD : W.cutLeft (𝟙 K.hostObj) ≫ W.whole.zMatchH = (K.hostObj ◁ W.whole.zMatchH) ≫ W.cutLeft (𝟙 K.hostObj) :=
    (W.whole.left_zMatchH).symm
  have hΛ := W.zMatchH_mul_loop W.whole.loopProjH W.whole.loopProjH_idem
  have key : ((((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) ▷ K.hostObj) ≫ K.hostMul) ≫
      W.whole.zMatchH = ((K.hostObj ⊗ K.hostObj) ◁ W.whole.zMatchH) ≫
      (((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) ▷ K.hostObj) ≫ K.hostMul := by
    calc ((((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) ▷ K.hostObj) ≫ K.hostMul) ≫
          W.whole.zMatchH
        = ((K.hostObj ◁ W.whole.loopProjH) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ K.hostMul) ≫ W.cutLeft (𝟙 K.hostObj) ≫ W.whole.zMatchH := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [reassoc_of% hcl]
      _ = (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ (((W.whole.loopProjH ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH)) ≫
            W.cutLeft (𝟙 K.hostObj) := by
          rw [hLD, MonoidalCategory.associator_naturality_middle_assoc]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((K.hostObj ◁ W.whole.zMatchH) ≫ (W.whole.loopProjH ▷ K.hostObj) ≫ K.hostMul)) ≫
            W.cutLeft (𝟙 K.hostObj) := by
          rw [hΛ]
      _ = ((K.hostObj ⊗ K.hostObj) ◁ W.whole.zMatchH) ≫ ((K.hostObj ◁ W.whole.loopProjH) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ K.hostMul) ≫ W.cutLeft (𝟙 K.hostObj) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_naturality_right_assoc,
            MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whisker_exchange]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc (((K.hostObj ◁ W.whole.loopProjH) ▷ K.hostObj)),
            hcl]
  have hV : W.whole.descentH =
      ((Real.sqrt W.V.dB : ℝ) : ℂ) • ((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) :=
    W.whole.descentH_eq
  have kV : ((W.whole.descentH ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH =
      ((K.hostObj ⊗ K.hostObj) ◁ W.whole.zMatchH) ≫ (W.whole.descentH ▷ K.hostObj) ≫ K.hostMul := by
    rw [hV]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    rw [key]
  have hℓV : ℓ = (ℓ ≫ D.adjoint W.whole.descentH) ≫ W.whole.descentH := by
    rw [Category.assoc, W.whole.descentH_coiso, hℓ]
  have e1 : ℓ ▷ K.hostObj =
      ((ℓ ≫ D.adjoint W.whole.descentH) ▷ K.hostObj) ≫ (W.whole.descentH ▷ K.hostObj) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← hℓV]
  calc ((ℓ ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH
      = ((ℓ ≫ D.adjoint W.whole.descentH) ▷ K.hostObj) ≫
          (((W.whole.descentH ▷ K.hostObj) ≫ K.hostMul) ≫ W.whole.zMatchH) := by
        rw [e1]; simp only [Category.assoc]
    _ = ((ℓ ≫ D.adjoint W.whole.descentH) ▷ K.hostObj) ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.whole.zMatchH) ≫
          (W.whole.descentH ▷ K.hostObj) ≫ K.hostMul := by rw [kV]
    _ = (Z ◁ W.whole.zMatchH) ≫ ((ℓ ≫ D.adjoint W.whole.descentH) ▷ K.hostObj) ≫
          (W.whole.descentH ▷ K.hostObj) ≫ K.hostMul := by rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = (Z ◁ W.whole.zMatchH) ≫ (ℓ ▷ K.hostObj) ≫ K.hostMul := by rw [e1, Category.assoc]

/-- **A crossed projection is a right module map for the loops**: for `ℓ` crossed-central, `D(x ℓ) = D(x) ℓ`. -/
theorem crossH_mul_right (t : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj) {Z : C} (ℓ : Z ⟶ K.hostObj)
    (hℓ : (W.V.e ⊗ₘ ℓ) ≫ K.hostMul = (W.V.e ⊗ₘ ℓ) ≫ Cr.hostCable ≫ K.hostMul) :
    ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ W.whole.crossH t =
      (W.whole.crossH t ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by
  rw [W.whole_crossH]
  calc ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ (λ_ K.hostObj).inv ≫
        (t ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫
        W.cutLeft (𝟙 K.hostObj)
      = (λ_ (K.hostObj ⊗ Z)).inv ≫ (t ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫
          W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ (K.hostObj ⊗ Z)).inv ≫ (t ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj K.hostObj Z).inv ≫
          ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ Z))) ≫
        (K.hostObj ◁ ((K.hostObj ◁ ℓ) ≫ K.hostMul)) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [W.whiskerLeft_mul_cutPass_cutRight_id ℓ hℓ, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ (K.hostObj ⊗ Z)).inv ≫ (t ▷ (K.hostObj ⊗ Z)) ≫
        (α_ K.hostObj K.hostObj (K.hostObj ⊗ Z)).hom ≫
        (K.hostObj ◁ ((α_ K.hostObj K.hostObj Z).inv ≫
          ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ Z))) ≫
        (α_ K.hostObj K.hostObj Z).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫
        K.hostMul := by
        rw [W.whiskerLeft_mul_cutLeft_id ℓ]
    _ = _ := by monoidal

/-! #### The right module law -/

/-- The loop projection commutes with the vacuum. -/
theorem loopProjH_vac : W.whole.loopProjH ≫ W.V.e = W.V.e ≫ W.whole.loopProjH := by
  rw [W.e_proj_zero]
  exact W.whole_loopProjH_comm (W.hostCut_proj 0)

/-- The centre projection of the vacuum is the loop projection on the vacuum. -/
theorem sepMorW_eq_vac_loopProjH : sepMorW D W.V.mul W.V.unit W.V.self = W.V.e ≫ W.whole.loopProjH := by
  rw [W.vac_loopProjH, W.V.proj_sepMorW]

/-- **The centre projection of the vacuum is idempotent.** -/
theorem sepMorW_idem : sepMorW D W.V.mul W.V.unit W.V.self ≫ sepMorW D W.V.mul W.V.unit W.V.self =
    sepMorW D W.V.mul W.V.unit W.V.self := by
  rw [W.sepMorW_eq_vac_loopProjH, Category.assoc, ← Category.assoc W.whole.loopProjH, W.loopProjH_vac,
    Category.assoc, W.whole.loopProjH_idem, ← Category.assoc, W.vac_idem]

/-- **The cup of the vacuum is symmetric for its centre projection**: `(Z ⊗ 1) m^* η = (1 ⊗ Z) m^* η`
(Lemma 15.17: the cup is symmetric for the loop projection). -/
theorem vacCup_sepMorW_symm : (W.V.unit ≫ D.adjoint W.V.mul) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) =
    (W.V.unit ≫ D.adjoint W.V.mul) ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) := by
  have hZ : W.V.e ≫ sepMorW D W.V.mul W.V.unit W.V.self = W.V.e ≫ W.whole.loopProjH := W.vac_loopProjH.symm
  have h1 : (W.V.e ⊗ₘ W.V.e) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) =
      (W.whole.loopProjH ▷ K.hostObj) ≫ (W.V.e ⊗ₘ W.V.e) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hZ, W.loopProjH_vac]
  have h2 : (W.V.e ⊗ₘ W.V.e) ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) =
      (K.hostObj ◁ W.whole.loopProjH) ≫ (W.V.e ⊗ₘ W.V.e) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hZ, W.loopProjH_vac]
  have hs := congrArg (· ≫ (W.V.e ⊗ₘ W.V.e)) W.cup_loopProjH_symm
  simp only [Category.assoc] at hs
  rw [W.vacCup_eq]
  simp only [Category.assoc]
  rw [h1, h2]
  exact hs

/-- **The Z control carries the centre projection on its second leg.** -/
theorem zControlH_sepMorW : W.V.zControlH ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) = W.V.zControlH := by
  unfold RangeCentre.zControlH
  rw [Linear.smul_comp, Category.assoc, ← MonoidalCategory.whisker_exchange]
  congr 1
  rw [← Category.assoc, ← W.vacCup_sepMorW_symm, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
    W.sepMorW_idem]

/-- The centre projection of the vacuum passes the host cable in the passing slot. -/
theorem sepMorW_cable : (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ Cr.hostCable =
    Cr.hostCable ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) :=
  W.sepMorW_flips

/-- The centre projection of the vacuum is natural for the host cable in the passed slot. -/
theorem sepMorW_cable_passed : (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) ≫ Cr.hostCable =
    Cr.hostCable ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) :=
  Cr.hostDetector_natural fun p => W.natural_sepMorW p

/-- The separability map beside the host, followed by the vacuum on both factors. -/
theorem sepMorW_vac_tensor : (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ (W.V.e ⊗ₘ W.V.e) =
    (W.V.e ⊗ₘ W.V.e) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) := by
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, W.V.sepMorW_proj, W.V.proj_sepMorW]

/-- The host beside the separability map, followed by the vacuum on both factors. -/
theorem vac_tensor_sepMorW : (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) ≫ (W.V.e ⊗ₘ W.V.e) =
    (W.V.e ⊗ₘ W.V.e) ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, W.V.sepMorW_proj, W.V.proj_sepMorW]

/-- **The centre of the vacuum passes the vacuum literally** (Lemma 15.17):
`m s (Z ⊗ 1) = m (Z ⊗ 1)`, from the passage of `Z` on both slots of the self-passage, crossed centrality of the range of
`Z` and the involution `s s = 1`. -/
theorem sepMorW_self_mul : (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.V.self ≫ W.V.mul =
    (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.V.mul := by
  have a1 := W.sepMorW_vac_tensor
  have a2 := W.sepMorW_cable
  have a3 := W.vac_tensor_sepMorW
  have a4 := W.sepMorW_cable_passed
  have hC : (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) ≫ W.V.mul =
      (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) ≫ W.V.self ≫ W.V.mul :=
    W.V.toRangePassage.crossed_sepMorW
  have hss := W.V.self_self
  have htm := W.V.tensor_mul
  have hse := W.self_eq_in
  generalize sepMorW D W.V.mul W.V.unit W.V.self = Zm at a1 a2 a3 a4 hC ⊢
  have hS : (Zm ▷ K.hostObj) ≫ W.V.self = W.V.self ≫ (K.hostObj ◁ Zm) := by
    rw [hse, ← Category.assoc, a1, Category.assoc, a2, Category.assoc]
  have hN : (K.hostObj ◁ Zm) ≫ W.V.self = W.V.self ≫ (Zm ▷ K.hostObj) := by
    rw [hse, ← Category.assoc, a3, Category.assoc, a4, Category.assoc]
  rw [reassoc_of% hS, hC, reassoc_of% hN, ← Category.assoc W.V.self W.V.self, hss]
  rw [← Category.assoc, ← a1, Category.assoc, htm]

/-- The centre projection passes the whole host through the passage of the vacuum. -/
theorem sepMorW_cutPass : (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.cutPass (𝟙 K.hostObj) =
    W.cutPass (𝟙 K.hostObj) ≫ (K.hostObj ◁ sepMorW D W.V.mul W.V.unit W.V.self) := by
  unfold cutPass
  rw [MonoidalCategory.tensorHom_id, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, W.V.sepMorW_proj]
  conv_lhs => rw [← W.V.proj_sepMorW]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, W.sepMorW_cable, Category.assoc]

/-- The right action of the vacuum on the whole host after the host product: `x · (y · b) = (x y) · b`. -/
theorem whiskerLeft_cutRight_hostMul :
    (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) := by
  have core : (K.hostObj ◁ ((K.hostObj ◁ W.V.e) ≫ K.hostMul)) ≫ K.hostMul =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫ (K.hostObj ◁ W.V.e) ≫ K.hostMul := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Cr.hostMul_assoc',
      MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc]
  unfold cutRight
  rw [MonoidalCategory.id_tensorHom]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
  rw [core]

/-- **The end cut is a right module map for the vacuum**: `D(y · b) = D(y) · b`. The second leg of the Z control lies
in the centre of the vacuum, which passes the vacuum literally. -/
theorem zMatchH_right :
    (W.whole.zMatchH ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) = W.cutRight (𝟙 K.hostObj) ≫ W.whole.zMatchH := by
  have hD : W.whole.zMatchH = (λ_ K.hostObj).inv ≫ (W.V.zControlH ▷ K.hostObj) ≫
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫
        W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
    rw [RangeBimodule.zMatchH_eq, W.whole_crossH]
    conv_lhs => rw [← W.zControlH_sepMorW]
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hPR : (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫ W.cutPass (𝟙 K.hostObj) =
      (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.self) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutRight (𝟙 K.hostObj) ▷ K.hostObj) :=
    W.whole.pass_right
  have hRA : (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutRight (𝟙 K.hostObj) ▷ K.hostObj) ≫
      W.cutRight (𝟙 K.hostObj) = (K.hostObj ◁ W.V.mul) ≫ W.cutRight (𝟙 K.hostObj) :=
    W.whole.right_assoc.symm
  have hRA' : (W.cutRight (𝟙 K.hostObj) ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.V.mul) ≫ W.cutRight (𝟙 K.hostObj) := by
    rw [← hRA, Iso.hom_inv_id_assoc]
  have hK1 : (sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫ (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫
      W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) =
      (sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) := by
    have hz : (sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom =
        (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj)) := by
      rw [MonoidalCategory.associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        W.sepMorW_cutPass, MonoidalCategory.comp_whiskerRight_assoc,
        MonoidalCategory.associator_naturality_middle]
    calc (sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫ (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫
          W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)
        = ((sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
            (K.hostObj ◁ W.V.self) ≫ (K.hostObj ◁ W.V.mul) ≫ W.cutRight (𝟙 K.hostObj) := by
          rw [reassoc_of% hPR, hRA]; simp only [Category.assoc]
      _ = (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.V.self ≫ W.V.mul)) ≫
            W.cutRight (𝟙 K.hostObj) := by
          rw [hz]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom ≫
            (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.V.mul)) ≫
            W.cutRight (𝟙 K.hostObj) := by
          rw [W.sepMorW_self_mul]
      _ = ((sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutPass (𝟙 K.hostObj) ▷ K.hostObj) ≫
            (α_ K.hostObj K.hostObj K.hostObj).hom) ≫ (K.hostObj ◁ W.V.mul) ≫ W.cutRight (𝟙 K.hostObj) := by
          rw [hz]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
          rw [hRA']
  have hcomm : (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) =
      (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫ W.cutLeft (𝟙 K.hostObj) := by
    have hc : (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (W.cutLeft (𝟙 K.hostObj) ▷ K.hostObj) ≫
        W.cutRight (𝟙 K.hostObj) = (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫ W.cutLeft (𝟙 K.hostObj) :=
      W.whole.commute
    rw [← hc, Iso.hom_inv_id_assoc]
  rw [hD]
  calc (((λ_ K.hostObj).inv ≫ (W.V.zControlH ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
        (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫ W.cutPass (𝟙 K.hostObj) ≫
          W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj)) ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)
      = 𝟙 _ ⊗≫ (W.V.zControlH ▷ (K.hostObj ⊗ K.hostObj)) ⊗≫
          (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫
            (α_ K.hostObj K.hostObj K.hostObj).inv ≫
            ((W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ⊗≫
          W.cutLeft (𝟙 K.hostObj) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [hcomm]
        monoidal
    _ = 𝟙 _ ⊗≫ (W.V.zControlH ▷ (K.hostObj ⊗ K.hostObj)) ⊗≫
          (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ (K.hostObj ⊗ K.hostObj)) ≫
            (K.hostObj ◁ W.cutRight (𝟙 K.hostObj)) ≫
            W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ⊗≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [hK1]
    _ = W.cutRight (𝟙 K.hostObj) ≫ (λ_ K.hostObj).inv ≫ (W.V.zControlH ▷ K.hostObj) ≫
        (α_ K.hostObj K.hostObj K.hostObj).hom ≫ (K.hostObj ◁ ((sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) ≫
          W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
        conv_rhs => rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc]
        monoidal

/-- **The end cut is a right module map over its range**: `D(x ℓ) = D(x) ℓ` for `ℓ` fixed by `D`. The range of `D`
is that of `V = d_B^(1/2) λ (1 ⊗ Λ) = d_B^(1/2) c (Λ ⊗ 1) ρ`, the loops passed and multiplied by the vacuum on the
right. -/
theorem zMatchH_mul_right {Z : C} {ℓ : Z ⟶ K.hostObj} (hℓ : ℓ ≫ W.whole.zMatchH = ℓ) :
    ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ W.whole.zMatchH = (W.whole.zMatchH ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by
  have hΛ : ((K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul) ≫ W.whole.zMatchH =
      (W.whole.zMatchH ▷ K.hostObj) ≫ (K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul := by
    rw [RangeBimodule.zMatchH_eq]
    exact W.crossH_mul_right _ W.whole.loopProjH W.whole_crossed
  have hR : W.cutRight (𝟙 K.hostObj) ≫ W.whole.zMatchH = (W.whole.zMatchH ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) :=
    W.zMatchH_right.symm
  set V' : K.hostObj ⊗ K.hostObj ⟶ K.hostObj := (W.whole.loopProjH ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)
    with hV'
  have key : ((K.hostObj ◁ V') ≫ K.hostMul) ≫ W.whole.zMatchH =
      (W.whole.zMatchH ▷ (K.hostObj ⊗ K.hostObj)) ≫ (K.hostObj ◁ V') ≫ K.hostMul := by
    have e0 : (K.hostObj ◁ V') ≫ K.hostMul = (α_ K.hostObj K.hostObj K.hostObj).inv ≫
        ((K.hostObj ◁ W.whole.loopProjH) ▷ K.hostObj) ≫ (K.hostMul ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj) := by
      rw [hV', MonoidalCategory.whiskerLeft_comp, Category.assoc, W.whiskerLeft_cutRight_hostMul,
        ← MonoidalCategory.associator_inv_naturality_middle_assoc]
    rw [e0]
    calc ((α_ K.hostObj K.hostObj K.hostObj).inv ≫ ((K.hostObj ◁ W.whole.loopProjH) ▷ K.hostObj) ≫
          (K.hostMul ▷ K.hostObj) ≫ W.cutRight (𝟙 K.hostObj)) ≫ W.whole.zMatchH
        = (α_ K.hostObj K.hostObj K.hostObj).inv ≫
          ((((K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul) ≫ W.whole.zMatchH) ▷ K.hostObj) ≫
            W.cutRight (𝟙 K.hostObj) := by
          simp only [Category.assoc]
          rw [hR]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = (α_ K.hostObj K.hostObj K.hostObj).inv ≫
          (((W.whole.zMatchH ▷ K.hostObj) ≫ (K.hostObj ◁ W.whole.loopProjH) ≫ K.hostMul) ▷ K.hostObj) ≫
            W.cutRight (𝟙 K.hostObj) := by rw [hΛ]
      _ = _ := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [← MonoidalCategory.associator_inv_naturality_left_assoc]
  have hV : W.whole.descentH = ((Real.sqrt W.V.dB : ℝ) : ℂ) • (W.cutPass (𝟙 K.hostObj) ≫ V') := by
    rw [W.whole.descentH_eq, hV']
    change _ • ((K.hostObj ◁ W.whole.loopProjH) ≫ W.cutLeft (𝟙 K.hostObj)) = _
    rw [W.whole_loopProjH_crossed, ← Category.assoc, W.whole_loopProjH_passage, Category.assoc]
  set g : Z ⟶ K.hostObj ⊗ K.hostObj :=
    ((Real.sqrt W.V.dB : ℝ) : ℂ) • (ℓ ≫ D.adjoint W.whole.descentH ≫ W.cutPass (𝟙 K.hostObj)) with hg
  have hℓV : ℓ = g ≫ V' := by
    calc ℓ = ℓ ≫ D.adjoint W.whole.descentH ≫ W.whole.descentH := by rw [W.whole.descentH_coiso, hℓ]
      _ = g ≫ V' := by
        nth_rewrite 2 [hV]
        rw [hg, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp]
        simp only [Category.assoc]
  have e1 : K.hostObj ◁ ℓ = (K.hostObj ◁ g) ≫ (K.hostObj ◁ V') := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← hℓV]
  calc ((K.hostObj ◁ ℓ) ≫ K.hostMul) ≫ W.whole.zMatchH
      = (K.hostObj ◁ g) ≫ (((K.hostObj ◁ V') ≫ K.hostMul) ≫ W.whole.zMatchH) := by
        rw [e1]; simp only [Category.assoc]
    _ = (K.hostObj ◁ g) ≫ (W.whole.zMatchH ▷ (K.hostObj ⊗ K.hostObj)) ≫ (K.hostObj ◁ V') ≫ K.hostMul := by
        rw [key]
    _ = (W.whole.zMatchH ▷ Z) ≫ (K.hostObj ◁ g) ≫ (K.hostObj ◁ V') ≫ K.hostMul := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (W.whole.zMatchH ▷ Z) ≫ (K.hostObj ◁ ℓ) ≫ K.hostMul := by rw [e1, Category.assoc]

/-! #### The maps of the end cut through the passage -/

/-- **The end cut through the passage of the vacuum with the scale `k² d_B` has the maps of an end cut**
(Lemma 15.17). -/
theorem endCutPass_maps : W.EndCutMaps (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) where
  idem := W.endCutPass_idem
  adjoint := W.endCutPass_adjoint
  mul_left hℓ := by
    rw [W.endCutPass_eq_zMatchH] at hℓ ⊢
    exact W.zMatchH_mul_left hℓ
  mul_right hℓ := by
    rw [W.endCutPass_eq_zMatchH] at hℓ ⊢
    exact W.zMatchH_mul_right hℓ
  hostProj_comm := W.endCutPass_hostProj_comm
  loopProjH_comm := W.endCutPass_loopProjH
  vac := W.vac_endCutPass
  natural := W.endCutPass_natural
  flips := W.endCutPass_flips

end CutVacuumCentre

namespace FineCut

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

/-- **At a fine cut the end cut through the passage of the vacuum with the scale `k² d_B` has the maps of an end
cut** (Lemma 15.17). -/
theorem vacuum_endCutPass_maps :
    c.vacuum.EndCutMaps (c.vacuum.endCutPass ((c.vacuum.k : ℂ) ^ 2 * (c.vacuum.V.dB : ℂ))) :=
  c.vacuum.endCutPass_maps

end FineCut

end SymPlGH.Evaluation.Odd.Fine
