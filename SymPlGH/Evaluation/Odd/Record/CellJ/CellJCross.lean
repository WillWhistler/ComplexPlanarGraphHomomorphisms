module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra
public import SymPlGH.Evaluation.Odd.Structure.RestrictedDetector
public import SymPlGH.Evaluation.Odd.Fine.CutCentreComm

/-!
# The comparison range in the passing slot of the host cable (Section 15)

Lemma 15.17 (the grade projections, the Z controls and the crossed-commutant projections
are kept by the crossings (naturality for the actions of B, and the code passage acting literally on copies), so the
product restricts to J), Section 15 (the opened positions covariant at the same position under F(R)
and every F(c_(D,Y))), Lemma 15.17 (the loop projection is made of the separability tensor of the
vacuum, its two actions and its passage).

* `DetectorPassage.Flips.smul`, `Flips.insertPoint`: a multiple of a map of detectors, and a literally passing point
  inserted before a map of the cable;
* `CutStrands.strandPair`, `CutStrands.totalZero_twist`: the total-zero pair `∑_a Π_a ⊗ Π_(-a)` of a strand, and the
  total-zero projection of two host letters as the twist-conjugate of the total-zero pairs of the two strands;
* `CutCrossingsCore.totalZero_flips`, `CutCrossingsCore.totalZero_cable3`: when the total-zero pair of each strand
  is a map of the cable of its passages (`PairsPass`), the total-zero projection of two host letters passes every
  object in the passing slot (the twist of two hosts being a map of detectors, `twist_flipsCable`), the host
  through `hostCable3` in particular;
* `CutVacuumCentre.loopProjH_natural`, `CutVacuumCentre.loopProjH_flips`: the loop projection of the whole host is
  natural for both strands, and it passes the host in the passing slot, since the cup of the vacuum passes the host
  literally and the actions and the passage of the vacuum pass by the product and braid relations of the host cable;
  `CutVacuumCentre.loopPair_cable3`, `CutVacuumCentre.loopPair_passed3`: the loop projections of two host letters
  pass the host through `hostCable3`, and the loop projection of the passed host is natural for it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A multiple of a map of detectors is a map of detectors. -/
theorem Flips.smul {X Y : DetectorPassage d} {f : X.obj ⟶ Y.obj} {T : C} (c : ℂ) (hf : Flips X Y f T) :
    Flips X Y (c • f) T := by
  unfold Flips at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- **A literally passing point inserted before a map of the cable gives a map of detectors.** -/
theorem Flips.insertPoint {X Y Z : DetectorPassage d} {e : 𝟙_ C ⟶ X.obj} {f : X.obj ⊗ Y.obj ⟶ Z.obj} {T : C}
    (he : X.UnitFlip e T) (hf : Flips (DetectorPassage.cable X Y) Z f T) :
    Flips Y Z ((λ_ Y.obj).inv ≫ (e ▷ Y.obj) ≫ f) T := by
  unfold Flips at *
  unfold DetectorPassage.UnitFlip at he
  have hx : (e ▷ T) ≫ X.pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ e) := by
    rw [← he, Iso.hom_inv_id_assoc]
  have hf' : (f ▷ T) ≫ Z.pass T = cablePass X Y T ≫ (T ◁ f) := hf
  calc (((λ_ Y.obj).inv ≫ (e ▷ Y.obj) ≫ f) ▷ T) ≫ Z.pass T
      = ((λ_ Y.obj).inv ▷ T) ≫ ((e ▷ Y.obj) ▷ T) ≫ cablePass X Y T ≫ (T ◁ f) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hf']
    _ = ((λ_ Y.obj).inv ▷ T) ≫ (α_ (𝟙_ C) Y.obj T).hom ≫ ((𝟙_ C) ◁ Y.pass T) ≫ (α_ (𝟙_ C) T Y.obj).inv ≫
          (((e ▷ T) ≫ X.pass T) ▷ Y.obj) ≫ (α_ T X.obj Y.obj).hom ≫ (T ◁ f) := by
        unfold cablePass
        simp only [Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
          comp_whiskerRight_assoc]
    _ = Y.pass T ≫ (T ◁ ((λ_ Y.obj).inv ≫ (e ▷ Y.obj) ≫ f)) := by
        rw [hx]
        monoidal

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_id natural_associator
  natural_whiskerLeft natural_whiskerRight natural_associator_inv natural_leftUnitor_inv
  natural_tensorHom natural_adjoint natural_smul)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutStrands

variable (K : CutStrands R)

/-- **The total-zero pair of a strand** (Section 15): `∑_a Π_a ⊗ Π_(-a)`. -/
def strandPair (p : Bool) :
    (K.strand p).A.obj ⊗ (K.strand p).A.obj ⟶ (K.strand p).A.obj ⊗ (K.strand p).A.obj :=
  ∑ a, (K.strand p).proj a ⊗ₘ (K.strand p).proj (-a)

/-- **The total-zero projection of two host letters is the twist-conjugate of the total-zero pairs of the two
strands** (Section 15): the positions are covariant under the twist (`τ_cov`). -/
theorem totalZero_twist :
    K.totalZero ≫ twist K.KR.A.obj K.KL.A.obj K.τ =
      twist K.KR.A.obj K.KL.A.obj K.τ ≫ (K.strandPair true ⊗ₘ K.strandPair false) := by
  change (∑ g : K.KR.ι × K.KL.ι, (K.KR.proj g.1 ⊗ₘ K.KL.proj g.2) ⊗ₘ (K.KR.proj (-g).1 ⊗ₘ K.KL.proj (-g).2)) ≫
      twist K.KR.A.obj K.KL.A.obj K.τ =
    twist K.KR.A.obj K.KL.A.obj K.τ ≫ ((∑ a, K.KR.proj a ⊗ₘ K.KR.proj (-a)) ⊗ₘ (∑ b, K.KL.proj b ⊗ₘ K.KL.proj (-b)))
  rw [Preadditive.sum_comp, Fintype.sum_prod_type, CategoryTheory.sum_tensor, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [CategoryTheory.tensor_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Prod.fst_neg, Prod.snd_neg]
  exact twist_natural K.τ (K.KR.proj a) (K.KL.proj b) (K.KR.proj (-a)) (K.KL.proj (-b)) (K.KR.proj (-a))
    (K.KL.proj b) (K.τ_cov (-a) b)

end CutStrands

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

include Cr in
/-- The twist is unitary. -/
theorem twist_unitary :
    SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ ≫
        D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) = 𝟙 _ ∧
      D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) ≫
        SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ = 𝟙 _ := by
  constructor
  · rw [twist_adjoint, twist_comp, Cr.twistPassage.unitary', twist_id]
  · rw [twist_adjoint, twist_comp, K.τ_unitary, twist_id]

/-- **The total-zero pairs of the strands pass every object** in the passing slot of the cable of their passages:
the input of `totalZero_flips`, the opened form of Lemma 13.3 for the pair. -/
def PairsPass : Prop :=
  ∀ (p : Bool) (T : C), DetectorPassage.Flips (DetectorPassage.cable (Cr.Xs p) (Cr.Xs p))
    (DetectorPassage.cable (Cr.Xs p) (Cr.Xs p)) (K.strandPair p) T

/-- **The total-zero projection of two host letters passes every object in the passing slot**, given that the
total-zero pairs of the strands do. -/
theorem totalZero_flips (hP : Cr.PairsPass) (T : C) :
    DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) K.totalZero T := by
  have htw := Cr.twist_flipsCable T
  have hadj := htw.adjoint
  have hpp := (hP true T).cable (hP false T)
  have e : K.totalZero = SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ ≫
      (K.strandPair true ⊗ₘ K.strandPair false) ≫
      D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) := by
    calc K.totalZero = (K.totalZero ≫ SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) ≫
          D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) := by
          rw [Category.assoc, Cr.twist_unitary.1, Category.comp_id]
      _ = (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ ≫
            (K.strandPair true ⊗ₘ K.strandPair false)) ≫
          D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ) :=
          congrArg (· ≫ D.adjoint (SymPlGH.Evaluation.Odd.Fine.twist K.KR.A.obj K.KL.A.obj K.τ)) K.totalZero_twist
      _ = _ := Category.assoc _ _ _
  rw [e]
  exact htw.comp (hpp.comp hadj)

/-- **The total-zero projection of the passing pair keeps the host cable** `hostCable3`. -/
theorem totalZero_cable3 (hP : Cr.PairsPass) :
    (K.totalZero ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ K.totalZero) :=
  Cr.totalZero_flips hP K.hostObj

/-- **The grades of the passed host are natural for `hostCable3`.** -/
theorem hostProj_passed3 (g : K.KR.ι × K.KL.ι) :
    ((K.hostObj ⊗ K.hostObj) ◁ K.hostProj g) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostProj g ▷ (K.hostObj ⊗ K.hostObj)) :=
  DetectorPassage.cable_natural (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p g)
    (Cr.hostDetector_natural fun p => Cr.strand_natural_hostProj p g)

end CutCrossingsCore

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- The loop projection of the whole host, written out (Lemma 15.17): `x ↦ w₁ · κ(w₂ ⊗ x)`. -/
theorem loopProjH_formula : W.whole.loopProjH =
    (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
      (K.hostObj ◁ (W.cutPass (𝟙 K.hostObj) ≫ W.cutRight (𝟙 K.hostObj))) ≫ W.cutLeft (𝟙 K.hostObj) := by
  rw [RangeBimodule.loopProjH_eq]
  simp only [RangeBimodule.crossH, whole, bimodule_pass, bimodule_right, bimodule_left]

/-- The vacuum projection is natural for both strands. -/
alias vac_natural := SymPlGH.Evaluation.Odd.Fine.CutVacuumCentre.natural_e

/-- **The loop projection of the whole host is natural for both strands** (in the passed slot). -/
theorem loopProjH_natural (p : Bool) : (Cr.Xs p).Natural W.whole.loopProjH := by
  have hmul : (Cr.Xs p).Natural W.V.mul := by
    rw [W.mul_eq]
    exact natural_smul _ (natural_comp (natural_tensorHom (W.vac_natural p) (W.vac_natural p))
      (natural_comp (Cr.strand_natural_hostMul p) (W.vac_natural p)))
  have hunit : (Cr.Xs p).Natural W.V.unit := by
    rw [W.unit_eq]
    exact natural_smul _ (Cr.strand_natural_hostUnit p)
  have hcup : (Cr.Xs p).Natural (W.V.unit ≫ D.adjoint W.V.mul) := natural_comp hunit (natural_adjoint hmul)
  have hcp : (Cr.Xs p).Natural (W.cutPass (𝟙 K.hostObj)) :=
    natural_comp (natural_tensorHom (W.vac_natural p) (natural_id _)) (Cr.strand_natural_cablePass p K.hostObj)
  have hcr : (Cr.Xs p).Natural (W.cutRight (𝟙 K.hostObj)) :=
    natural_smul _ (natural_comp (natural_tensorHom (natural_id _) (W.vac_natural p)) (Cr.strand_natural_hostMul p))
  have hcl : (Cr.Xs p).Natural (W.cutLeft (𝟙 K.hostObj)) :=
    natural_smul _ (natural_comp (natural_tensorHom (W.vac_natural p) (natural_id _)) (Cr.strand_natural_hostMul p))
  rw [W.loopProjH_formula]
  exact natural_comp (natural_leftUnitor_inv _) (natural_comp (natural_whiskerRight hcup _)
    (natural_comp (natural_associator _ _ _) (natural_comp (natural_whiskerLeft _ (natural_comp hcp hcr)) hcl)))

/-- The vacuum projection passes the host in the passing slot. -/
theorem vac_flips : DetectorPassage.Flips Cr.hostDetector Cr.hostDetector W.V.e K.hostObj :=
  W.cable_passing_vac

/-- **The cup of the vacuum passes the host literally.** -/
theorem cup_unitFlip :
    (DetectorPassage.cable Cr.hostDetector Cr.hostDetector).UnitFlip (W.V.unit ≫ D.adjoint W.V.mul) K.hostObj := by
  have h := Cr.hostCable_passing_cup
  have hee : ((W.V.e ⊗ₘ W.V.e) ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ (W.V.e ⊗ₘ W.V.e)) :=
    DetectorPassage.Flips.cable W.vac_flips W.vac_flips
  have hw : W.V.unit ≫ D.adjoint W.V.mul = (((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫
      D.adjoint K.hostMul) ≫ (W.V.e ⊗ₘ W.V.e) := by
    rw [W.vac_cup]
    simp only [Category.assoc]
  show (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3 =
    (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul))
  calc (λ_ K.hostObj).inv ≫ ((W.V.unit ≫ D.adjoint W.V.mul) ▷ K.hostObj) ≫ Cr.hostCable3
      = (λ_ K.hostObj).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ▷
          K.hostObj) ≫ ((W.V.e ⊗ₘ W.V.e) ▷ K.hostObj) ≫ Cr.hostCable3 := by
        rw [hw, comp_whiskerRight, Category.assoc]
    _ = ((λ_ K.hostObj).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ D.adjoint K.hostMul) ▷
          K.hostObj) ≫ Cr.hostCable3) ≫ (K.hostObj ◁ (W.V.e ⊗ₘ W.V.e)) := by
        rw [hee]
        simp only [Category.assoc]
    _ = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ (W.V.unit ≫ D.adjoint W.V.mul)) := by
        rw [h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hw]

/-- **The loop projection of the whole host passes the host in the passing slot.** -/
theorem loopProjH_flips :
    DetectorPassage.Flips Cr.hostDetector Cr.hostDetector W.whole.loopProjH K.hostObj := by
  have hM : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
      K.hostMul K.hostObj := Cr.hostMul_mulFlip K.hostObj
  have hC : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostCable K.hostObj := by
    show (Cr.hostCable ▷ K.hostObj) ≫ Cr.hostCable3 = Cr.hostCable3 ≫ (K.hostObj ◁ Cr.hostCable)
    have h := Cr.hostCable_braid
    simp only [CutCrossingsCore.hostCable3, Category.assoc] at h ⊢
    exact h
  have hId := DetectorPassage.Flips.id Cr.hostDetector K.hostObj
  have hcp : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector)
      (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) (W.cutPass (𝟙 K.hostObj)) K.hostObj :=
    (W.vac_flips.cable hId).comp hC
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
  rw [W.loopProjH_formula]
  exact DetectorPassage.Flips.insertPoint W.cup_unitFlip hf

/-- **The loop projections of the passing pair keep the host cable** `hostCable3`. -/
theorem loopPair_cable3 :
    ((W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ▷ K.hostObj) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (K.hostObj ◁ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH)) :=
  DetectorPassage.Flips.cable W.loopProjH_flips W.loopProjH_flips

/-- **The loop projection of the passed host is natural for `hostCable3`.** -/
theorem loopProjH_passed3 :
    ((K.hostObj ⊗ K.hostObj) ◁ W.whole.loopProjH) ≫ Cr.hostCable3 =
      Cr.hostCable3 ≫ (W.whole.loopProjH ▷ (K.hostObj ⊗ K.hostObj)) :=
  DetectorPassage.cable_natural (Cr.hostDetector_natural fun p => W.loopProjH_natural p)
    (Cr.hostDetector_natural fun p => W.loopProjH_natural p)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
