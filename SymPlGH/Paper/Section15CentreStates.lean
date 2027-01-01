module

public import SymPlGH.Evaluation.Odd.Fine.CutCentreComm
public import SymPlGH.Evaluation.Odd.Fine.CutLoopZero
public import SymPlGH.Evaluation.Odd.Fine.FlatCupAction
public import SymPlGH.Evaluation.Odd.Record.LineBends
public import SymPlGH.Evaluation.Odd.Structure.CentreMulClosed
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts

/-!
# The centre of the vacuum on its states

At a cut with crossings `Cr` and vacuum `W`, let `Z = sepMorW m η s` be the centre projection of the vacuum. A
**centre state** is a state `t : 𝟙 ⟶ H` of the host fixed by `Z` (`IsCentreState`). States are maps from the
unit, so the tensor of two of them is balanced: `t ⊗ u : 𝟙 ⟶ H ⊗ H`. The flip of centre states by the host cable,
`c (t ⊗ u) = u ⊗ t`, is the named input `StatesFlip`. With it:

* `centreState_vac`, `centreState_loop`: a centre state lies in the vacuum and is a loop of grade zero;
* `centreState_crossed`: a centre state is crossed-central, `(P ⊗ t) μ = (P ⊗ t) c μ`;
* `centreStateMul`: the product of states, `λ⁻¹ (t ⊗ u) μ`;
* `centreStateMul_comm`: **centre states commute** under the host product, given `StatesFlip`;
* `cable_pair_inner`: **the host cable preserves the inner products of pairs of centre states**, given
  `StatesFlip`: `(t' ⊗ u')^* c^* c (t ⊗ u) = (u' ⊗ t')^* (u ⊗ t)`, since both pairs are flipped;
* `centre_tensor_mul_fix`: the centre is closed under the product, `(Z ⊗ Z) m Z = (Z ⊗ Z) m`;
  `centreStateMul_isCentre`: **the product of two centre states is a centre state**; `unit_isCentre`: **the unit
  of the host is a centre state**;
* `centreStateMul_eq_comp`: the product of states is the left multiplication by the first, applied to the second;
* in the balanced word category, `stateVec t = mat t · 1_K` is the flat vector of a state, and
  `stateVec_centreStateMul`: **the flat vector of a product of states is the flat product of the balanced tensor
  of their flat vectors**, `μ (balancedVec (stateVec t) (stateVec u))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **A centre state**: a state of the host fixed by the centre projection of the vacuum. -/
def IsCentreState (t : 𝟙_ C ⟶ K.hostObj) : Prop := t ≫ sepMorW D W.V.mul W.V.unit W.V.self = t

/-- **The flip of centre states by the host cable**: `c (t ⊗ u) = u ⊗ t` for centre states `t`, `u`. -/
def StatesFlip : Prop :=
  ∀ t u : 𝟙_ C ⟶ K.hostObj, IsCentreState W t → IsCentreState W u →
    (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u) ≫ Cr.hostCable = (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ t)

/-- The product of two states of the host. -/
def centreStateMul (t u : 𝟙_ C ⟶ K.hostObj) : 𝟙_ C ⟶ K.hostObj := (λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u) ≫ K.hostMul

variable {W}

/-- A centre state is a loop of grade zero. -/
theorem centreState_loop {t : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t) : t ≫ (W.piece 0).loopProjH = t := by
  rw [W.piece_zero_loopProjH]; exact ht

/-- A centre state lies in the vacuum. -/
theorem centreState_vac {t : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t) : t ≫ K.hostProj 0 = t := by
  rw [← centreState_loop ht, Category.assoc, W.piece_loopProjH_proj]

/-- **A centre state is crossed-central**: `(P ⊗ t) μ = (P ⊗ t) c μ`. -/
theorem centreState_crossed {t : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t) :
    (W.V.e ⊗ₘ t) ≫ K.hostMul = (W.V.e ⊗ₘ t) ≫ Cr.hostCable ≫ K.hostMul :=
  W.loop_zero_crossed (centreState_loop ht)

/-- **Centre states commute** under the host product, given the flip of centre states by the host cable. -/
theorem centreStateMul_comm (hβ : StatesFlip W) {t u : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t)
    (hu : IsCentreState W u) : centreStateMul t u = centreStateMul u t := by
  have hte : t ≫ W.V.e = t := by rw [W.e_proj_zero]; exact centreState_vac ht
  have htu : t ⊗ₘ u = (t ⊗ₘ 𝟙 (𝟙_ C)) ≫ (W.V.e ⊗ₘ u) := by
    rw [tensorHom_comp_tensorHom, hte, Category.id_comp]
  unfold centreStateMul
  rw [htu, Category.assoc, centreState_crossed hu, ← Category.assoc (t ⊗ₘ 𝟙 (𝟙_ C)), ← htu,
    ← Category.assoc (t ⊗ₘ u), ← Category.assoc, hβ t u ht hu, Category.assoc]

/-- **The host cable preserves the inner products of pairs of centre states**, given their flip. -/
theorem cable_pair_inner (hβ : StatesFlip W) {t u t' u' : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t)
    (hu : IsCentreState W u) (ht' : IsCentreState W t') (hu' : IsCentreState W u') :
    ((λ_ (𝟙_ C)).inv ≫ (t ⊗ₘ u) ≫ Cr.hostCable) ≫ D.adjoint ((λ_ (𝟙_ C)).inv ≫ (t' ⊗ₘ u') ≫ Cr.hostCable) =
      ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ t)) ≫ D.adjoint ((λ_ (𝟙_ C)).inv ≫ (u' ⊗ₘ t')) := by
  rw [hβ t u ht hu, hβ t' u' ht' hu']

section Closed

open Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **The centre is closed under the product**: `(Z ⊗ Z) m Z = (Z ⊗ Z) m`. -/
theorem centre_tensor_mul_fix {H : C} (B : RangePassage D H) :
    (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul ≫ sepMorW D B.mul B.unit B.self =
      (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    B.toVacuumPassage.tensor_loopProj_mul_loopProj
  change (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫
      B.mul ≫ DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
    (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫
      B.mul at h
  rwa [B.und_sepMorW] at h

end Closed

/-- **The product of two centre states is a centre state.** -/
theorem centreStateMul_isCentre {t u : 𝟙_ C ⟶ K.hostObj} (ht : IsCentreState W t) (hu : IsCentreState W u) :
    IsCentreState W (centreStateMul t u) := by
  set Zc := sepMorW D W.V.mul W.V.unit W.V.self
  have hk : (W.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one W.k_mul
  have hte : t ≫ W.V.e = t := by rw [W.e_proj_zero]; exact centreState_vac ht
  have hue : u ≫ W.V.e = u := by rw [W.e_proj_zero]; exact centreState_vac hu
  have hee : (t ⊗ₘ u) ≫ (W.V.e ⊗ₘ W.V.e) = t ⊗ₘ u := by rw [tensorHom_comp_tensorHom, hte, hue]
  have hZZ : (t ⊗ₘ u) ≫ (Zc ⊗ₘ Zc) = t ⊗ₘ u := by rw [tensorHom_comp_tensorHom]; rw [ht, hu]
  have hfus : (t ⊗ₘ u) ≫ K.hostMul ≫ W.V.e = (t ⊗ₘ u) ≫ K.hostMul := by
    have h := K.hostProj_fusion 0 0
    rw [zero_add] at h
    rw [W.e_proj_zero, ← W.e_proj_zero, ← hee, W.e_proj_zero, Category.assoc, h, Category.assoc]
  have hV : (t ⊗ₘ u) ≫ W.V.mul = (W.k : ℂ) • ((t ⊗ₘ u) ≫ K.hostMul) := by
    rw [W.mul_eq, Linear.comp_smul, ← Category.assoc, hee, hfus]
  have hcl : (t ⊗ₘ u) ≫ W.V.mul ≫ Zc = (t ⊗ₘ u) ≫ W.V.mul := by
    rw [← hZZ, Category.assoc, centre_tensor_mul_fix W.V.toRangePassage]
    exact (Category.assoc _ _ _).symm
  unfold IsCentreState centreStateMul
  have e1 : (t ⊗ₘ u) ≫ K.hostMul = (W.k : ℂ)⁻¹ • ((t ⊗ₘ u) ≫ W.V.mul) := by
    rw [hV, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [Category.assoc, Category.assoc, ← Category.assoc (t ⊗ₘ u), e1, Linear.smul_comp, Category.assoc, hcl]

/-- **The unit of the host is a centre state.** -/
theorem unit_isCentre : IsCentreState W ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) := by
  have hk' : W.k' ≠ 0 := right_ne_zero_of_mul_eq_one W.k_mul
  set Zc := sepMorW D W.V.mul W.V.unit W.V.self with hZc
  have h : W.V.unit ≫ Zc = W.V.unit := W.V.unit_sepMorW
  rw [W.unit_eq, Linear.smul_comp] at h
  unfold IsCentreState
  have h2 := congrArg (fun z => W.k'⁻¹ • z) h
  simp only [smul_smul, inv_mul_cancel₀ hk', one_smul] at h2
  exact h2

/-- The product of states is the left multiplication by the first, applied to the second. -/
theorem centreStateMul_eq_comp (t u : 𝟙_ C ⟶ K.hostObj) :
    centreStateMul t u = u ≫ (λ_ K.hostObj).inv ≫ (t ▷ K.hostObj) ≫ K.hostMul := by
  unfold centreStateMul
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc ((λ_ (𝟙_ C)).inv),
    ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

section Flat

open Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {F : RefFrobenius K'} {L : Type}
  {A : L → BimCat F} {R' : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R'}

/-- **The flat vector of a state** of the host: `mat t · 1_K`. -/
def stateVec (t : 𝟙_ (BalObj A) ⟶ Ks.hostObj) : Ks.hostObj.bo.bim.ι → ℂ := mat (BalObj.hom t) *ᵥ unitVec F

/-- **The flat vector of a product of states is the flat product of the balanced tensor of their flat
vectors.** -/
theorem stateVec_centreStateMul (t u : 𝟙_ (BalObj A) ⟶ Ks.hostObj) :
    stateVec (centreStateMul t u) =
      mat (BalObj.hom Ks.hostMul) *ᵥ balancedVec (stateVec t) (stateVec u) := by
  rw [centreStateMul_eq_comp]
  unfold stateVec
  change mat (BalObj.hom u ≫ BalObj.hom ((λ_ Ks.hostObj).inv ≫ (t ▷ Ks.hostObj) ≫ Ks.hostMul)) *ᵥ unitVec F = _
  rw [mat_comp_mulVec]
  change mat ((λ_ Ks.hostObj.bo).inv ≫ (BalObj.hom t ▷ Ks.hostObj.bo) ≫ BalObj.hom Ks.hostMul) *ᵥ _ = _
  simp only [mat_comp_mulVec]
  rw [mat_leftUnitor_inv_mulVec]
  change mat (BalObj.hom Ks.hostMul) *ᵥ (mat (BalObj.hom t ▷ Ks.hostObj.bo) *ᵥ balancedVec (unitVec F) _) = _
  rw [mat_whiskerRight_balancedVec]

end Flat

end SymPlGH.Paper.Section15
