module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPositionUnits
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCut
public import SymPlGH.Evaluation.Odd.Structure.PinchPassage

/-!
# The end cut through the passage of the vacuum at a cut is the matched projection (Lemma 15.17)

Lemma 15.17 (`Λ_0 = Z`), Lemma 15.17 (the end cuts by the positions of `Z`).

At a cut with crossings and a vacuum `W`, the end cut through the passage of the vacuum (`endCutPass s`): the
controlled cup `s (Λ E ⊗ E) μ^* η` of the host, its second leg moved past the letter by the passage of the vacuum,
then the two host products. For complete block units `p_i` of the vacuum whose host states pass the host cable
literally:

* `cutCup_eq_sum`: **the controlled cup with the scale `k² d_B` is `Σ_i k p_i ⊗ k p_i`** (`vacCup_centre`, with
  `E Λ = E Z` on the vacuum, `vac_loopProjH`);
* `endCutPass_eq_endCut`: **the end cut through the passage is the end cut by the block units**, `x ↦ Σ_i p_i x p_i`.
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

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The controlled cup of the centre on the host** with a scale `s`: `s (Λ E ⊗ E) μ^* η`. -/
def cutCup (s : ℂ) : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  s • (K.hostUnitPt ≫ D.adjoint K.hostMul ≫ ((W.V.e ≫ W.whole.loopProjH) ⊗ₘ W.V.e))

/-- **The end cut through the passage of the vacuum** with a scale `s` (Lemma 15.17): `x ↦ t_1 κ(t_2, x)`.
-/
def endCutPass (s : ℂ) : K.hostObj ⟶ K.hostObj :=
  (λ_ K.hostObj).inv ≫ (W.cutCup s ▷ K.hostObj) ≫ (α_ K.hostObj K.hostObj K.hostObj).hom ≫
    (K.hostObj ◁ W.cutPass (𝟙 K.hostObj)) ≫ (α_ K.hostObj K.hostObj K.hostObj).inv ≫ (K.hostMul ▷ K.hostObj) ≫
    K.hostMul

/-- The host unit lies in the vacuum. -/
theorem hostUnitPt_vac : K.hostUnitPt ≫ W.V.e = K.hostUnitPt := by
  have h := W.V.unit_supp
  rw [W.unit_eq, Linear.smul_comp] at h
  have hk : W.k' ≠ 0 := right_ne_zero_of_mul (by rw [W.k_mul]; exact one_ne_zero)
  exact smul_right_injective _ hk h

/-- The cup of the vacuum is the cup of the host compressed to the vacuum: `m^* η = (E ⊗ E) μ^* η`. -/
theorem vacCup_eq : W.V.unit ≫ D.adjoint W.V.mul = K.hostUnitPt ≫ D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ W.V.e) := by
  have hkk : (W.k' : ℂ) * (starRingEnd ℂ) (W.k : ℂ) = 1 := by
    rw [Complex.conj_ofReal, mul_comm]; exact W.k_mul
  have he2 : D.adjoint (W.V.e ⊗ₘ W.V.e) = W.V.e ⊗ₘ W.V.e := by
    rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, W.V.e_adj,
      ← MonoidalCategory.tensorHom_def']
    exact MonoidalCategory.tensorHom_def _ _
  have hu : K.hostUnitPt ≫ W.V.e = K.hostUnitPt := W.hostUnitPt_vac
  have hmul : D.adjoint W.V.mul =
      (starRingEnd ℂ) (W.k : ℂ) • (W.V.e ≫ D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ W.V.e)) := by
    rw [W.mul_eq, map_smulₛₗ, D.adjoint_comp, D.adjoint_comp, W.V.e_adj, he2, Category.assoc]
  have hun : W.V.unit = W.k' • K.hostUnitPt := W.unit_eq
  rw [hmul, hun, Linear.smul_comp, Linear.comp_smul, smul_smul, hkk, one_smul, ← Category.assoc, hu]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : W.V.BlockUnits ι (𝟙 (𝟙_ C))}

/-- **The controlled cup with the scale `k² d_B` is the pair state of the block units** (Lemma 15.17):
`k² d_B (Λ E ⊗ E) μ^* η = Σ_i k p_i ⊗ k p_i`. -/
theorem cutCup_eq_sum (hU : U.Complete) :
    W.cutCup ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) = ∑ i, (λ_ (𝟙_ C)).inv ≫ (((W.k : ℂ) • U.p i) ⊗ₘ ((W.k : ℂ) • U.p i)) := by
  have hc := W.vacCup_centre hU
  rw [← Category.assoc, W.vacCup_eq] at hc
  have e1 : (W.V.e ⊗ₘ W.V.e) ≫ (sepMorW D W.V.mul W.V.unit W.V.self ▷ K.hostObj) =
      (W.V.e ≫ W.whole.loopProjH) ⊗ₘ W.V.e := by
    rw [W.vac_loopProjH, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have hc2 : K.hostUnitPt ≫ D.adjoint K.hostMul ≫ ((W.V.e ≫ W.whole.loopProjH) ⊗ₘ W.V.e) =
      ∑ j, ((W.V.dB : ℂ))⁻¹ • ((λ_ (𝟙_ C)).inv ≫ (U.p j ⊗ₘ U.p j)) := by
    rw [← e1]
    simpa only [Category.assoc] using hc
  have hdB : (W.V.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne'
  unfold cutCup
  rw [hc2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have et : (λ_ (𝟙_ C)).inv ≫ (((W.k : ℂ) • U.p i) ⊗ₘ ((W.k : ℂ) • U.p i)) =
      ((W.k : ℂ) * (W.k : ℂ)) • ((λ_ (𝟙_ C)).inv ≫ (U.p i ⊗ₘ U.p i)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def (U.p i), MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
      smul_smul]
  rw [et, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- **The end cut through the passage is the end cut by complete block units** whose host states pass the host cable
literally (Lemma 15.17): `x ↦ Σ_i p_i x p_i`. -/
theorem endCutPass_eq_endCut (hU : U.Complete)
    (hlitL : ∀ i, (λ_ K.hostObj).inv ≫ (W.posState U i ▷ K.hostObj) ≫ Cr.hostCable =
      (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ W.posState U i)) :
    W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ)) = W.endCut U.p := by
  have hk : (W.k : ℂ) ≠ 0 := left_ne_zero_of_mul (by rw [W.k_mul]; exact one_ne_zero)
  have hp : ∀ i, (U.p i ▷ K.hostObj) ≫ W.cutPass (𝟙 K.hostObj) =
      (λ_ K.hostObj).hom ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ U.p i) := by
    intro i
    have h := hlitL i
    unfold posState at h
    rw [U.supp i, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] at h
    have h' := smul_right_injective _ hk h
    have hc : (U.p i ▷ K.hostObj) ≫ W.cutPass (𝟙 K.hostObj) = (U.p i ▷ K.hostObj) ≫ Cr.hostCable := by
      unfold cutPass
      rw [MonoidalCategory.tensorHom_id, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, U.supp i]
    rw [hc]
    calc (U.p i ▷ K.hostObj) ≫ Cr.hostCable
        = (λ_ K.hostObj).hom ≫ ((λ_ K.hostObj).inv ≫ (U.p i ▷ K.hostObj) ≫ Cr.hostCable) := by
          rw [Iso.hom_inv_id_assoc]
      _ = (λ_ K.hostObj).hom ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ U.p i) := by rw [h']
  have e := Structure.pinch_eq_pass K.hostMul (W.cutPass (𝟙 K.hostObj)) (W.k : ℂ) U.p hp
  unfold endCut endCutPass
  rw [W.cutCup_eq_sum hU, e]
