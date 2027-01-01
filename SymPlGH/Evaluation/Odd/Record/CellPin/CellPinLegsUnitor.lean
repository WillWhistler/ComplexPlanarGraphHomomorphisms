module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Chains.MidActConj
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLeftUnitor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The legs of a chart moved to the letters of the host act in the middle as the legs themselves
(Lemma 15.17)

See Lemma 15.17.

The letters of the host are `d = Wᵛ ⊗ 𝟙` and `dᵛ = W ⊗ 𝟙`, with the same base words as `Wᵛ` and `W`. The right unitors
of `Wᵛ` and `W` and their inverses read as `1` on these base words (`pairReadAll_rho_cellWvW`), also
whiskered by a word in the wire, so the action in the middle of the legs of a chart moved to `d` and `dᵛ` (`cellLegRW`, `cellLegLW`) reads as the action
in the middle of the legs themselves (`pairReadAll_midTensor_legsW`), by `Chains.midTensor_conj` and the tensor rules.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.CBaseY

set_option hygiene false in
local notation "TyY" U:max => (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))

open scoped Notation.EActY

set_option maxHeartbeats 1600000 in
/-- **A unitor of `W` whiskered on the left by a word in the wire reads as `1`.** -/
theorem pairReadAll_whiskerLeft_rho_cellW {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) :
    pairReadAll Y (Z ◁ (ρ_ (cellW Y)).hom) =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (Z ⊗ cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (Z ⊗ cellW Y))) ℂ) := by
  have hh : (ρ_ (cellW Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))
  have e1 := pairReadAll_whiskerLeft Y hZ hh
  rw [(pairReadAll_rho_cellWvW Y).2.2.2] at e1
  have e2 := Fine.ltensorMat_one (Y := Fine.wordTy (YB) ((CBaseY) (cellW Y))) _ (cellPairPassMat_unitary' Y Z)
  exact e1.trans ((congrArg (fun M => M.submatrix (Prod.map id (cellAppendEquiv Y Z (cellW Y)))
    (Prod.map id (cellAppendEquiv Y Z (cellW Y)))) e2).trans
    (Matrix.submatrix_one_equiv ((Equiv.refl _).prodCongr (cellAppendEquiv Y Z (cellW Y)))))

set_option maxHeartbeats 1600000 in
/-- **A unitor of `Wᵛ` whiskered on the right by a word in the wire reads as `1`.** -/
theorem pairReadAll_rho_cellWv_whiskerRight {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) :
    pairReadAll Y ((ρ_ (cellWv Y)).hom ▷ Z) =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ Z)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ Z))) ℂ) := by
  have hh : (ρ_ (cellWv Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y))
  have e1 := pairReadAll_whiskerRight Y hh hZ
  rw [(pairReadAll_rho_cellWvW Y).2.2.1] at e1
  have e2 := Fine.rtensorMat_one (X := oneSlotPt S) (Y := Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (Z := Fine.wordTy (YB) ((CBaseY) Z))
  exact e1.trans ((congrArg (fun M => M.submatrix (Prod.map id (cellAppendEquiv Y (cellWv Y) Z))
    (Prod.map id (cellAppendEquiv Y (cellWv Y) Z))) e2).trans
    (Matrix.submatrix_one_equiv ((Equiv.refl _).prodCongr (cellAppendEquiv Y (cellWv Y) Z))))

set_option maxHeartbeats 4000000 in
/-- **The legs of a chart moved to the letters `d`, `dᵛ` of the host act in the middle as the legs themselves**
(Lemma 15.17): `pairReadAll (midTensor (cellLegRW χ) (cellLegLW χ)) = pairReadAll (midTensor r l)`,
`r = cellLegR χ`, `l = cellLegL χ`, on the common base words. -/
theorem pairReadAll_midTensor_legsW {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hH : cellWireWords Y H) (hr : (cellLegR Y χ).hom ∈ (EActY).actual)
    (hl : (cellLegL Y χ).hom ∈ (EActY).actual) :
    pairReadAll Y (Chains.midTensor (Y.cellLegRW χ) (Y.cellLegLW χ)) =
      pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ)) := by
  have hX : cellWireWords Y (H ⊗ H) := (cellPtRead Y).wire_tensor hH hH
  have hF : cellWireWords Y (cellW Y ⊗ 𝟙_ _) := wireListWord_wire Y [false]
  have hWvX : cellWireWords Y (cellWv Y ⊗ (H ⊗ H)) := (cellPtRead Y).wire_tensor rfl hX
  have e0 : Chains.midTensor (Y.cellLegRW χ) (Y.cellLegLW χ) =
      (((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)) ▷ (cellW Y ⊗ 𝟙_ _)) ≫
        ((cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom) ≫ Chains.midTensor (cellLegR Y χ) (cellLegL Y χ) ≫
          ((ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv) :=
    Chains.midTensor_conj (ρ_ (cellWv Y)) (ρ_ (cellW Y)) (cellLegR Y χ) (cellLegL Y χ)
  have hhWv : (ρ_ (cellWv Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y))
  have hhW : (ρ_ (cellW Y)).hom.hom ∈ (EActY).actual :=
    (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))
  have hiWv : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual :=
    ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))
  have hiW : (ρ_ (cellW Y)).inv.hom ∈ (EActY).actual :=
    ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellW Y))
  have a0 : ((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hhWv
  have a1 : (((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)) ▷ (cellW Y ⊗ 𝟙_ _)).hom ∈ (EActY).actual :=
    (EActY).whiskerRight_mem _ a0
  have a2 : ((cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hhW
  have am : (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ (ChainData.associator_inv_actual (act := EActY) _ _ _))
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).whiskerRight_mem _ hr))
        ((EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).whiskerLeft_mem _ hl)))
  have a5 : ((ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv).hom ∈ (EActY).actual := actual_tensorHom_cell Y hiWv hiW
  -- the reading of the first map
  have p0 := pairReadAll_rho_cellWv_whiskerRight Y hX
  have p1 := pairReadAll_whiskerRight Y a0 hF
  rw [p0] at p1
  have e2 := Fine.rtensorMat_one (X := oneSlotPt S) (Y := Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ (H ⊗ H))))
    (Z := Fine.wordTy (YB) ((CBaseY) (cellW Y)))
  have r1a := p1.trans ((congrArg (fun M => M.submatrix
    (Prod.map id (cellAppendEquiv Y (cellWv Y ⊗ (H ⊗ H)) (cellW Y)))
    (Prod.map id (cellAppendEquiv Y (cellWv Y ⊗ (H ⊗ H)) (cellW Y)))) e2).trans
    (Matrix.submatrix_one_equiv ((Equiv.refl _).prodCongr (cellAppendEquiv Y (cellWv Y ⊗ (H ⊗ H)) (cellW Y)))))
  have r1b := pairReadAll_whiskerLeft_rho_cellW Y hWvX
  have r2 := pairReadAll_rho_tensor_inv Y
  -- the composite
  have c1 := pairReadAll_comp Y (f := ((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)) ▷ (cellW Y ⊗ 𝟙_ _))
    (g := ((cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom) ≫ Chains.midTensor (cellLegR Y χ) (cellLegL Y χ) ≫
      ((ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv)) a1 ((EActY).comp_mem a2 ((EActY).comp_mem am a5))
  have c2 := pairReadAll_comp Y (f := (cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom)
    (g := Chains.midTensor (cellLegR Y χ) (cellLegL Y χ) ≫ ((ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv)) a2
    ((EActY).comp_mem am a5)
  have c3 := pairReadAll_comp Y (f := Chains.midTensor (cellLegR Y χ) (cellLegL Y χ))
    (g := (ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv) am a5
  refine (congrArg (pairReadAll Y) e0).trans (c1.trans ?_)
  refine (congrArg (fun M => M * pairReadAll Y (((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)) ▷ (cellW Y ⊗ 𝟙_ _)))
    (c2.trans (congrArg (fun M => M * pairReadAll Y ((cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom)) c3))).trans ?_
  have q1 := (congrArg (fun U : Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _))) (TyY (cellWv Y ⊗ cellW Y)) ℂ =>
      HMul.hMul (α := Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _))) (TyY (cellWv Y ⊗ cellW Y)) ℂ)
        (β := Matrix (TyY (cellWv Y ⊗ cellW Y)) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) ℂ) U
          (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ)))) r2).trans
    (Matrix.one_mul (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ))))
  have q2 := (congrArg (fun U : Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _)))
      (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) ℂ =>
      HMul.hMul (α := Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _))) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) ℂ)
        (β := Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ) U
          (pairReadAll Y ((cellWv Y ⊗ (H ⊗ H)) ◁ (ρ_ (cellW Y)).hom))) q1).trans
    ((congrArg (fun V : Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y))
      (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ =>
      HMul.hMul (α := Matrix (TyY (cellWv Y ⊗ cellW Y)) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) ℂ)
        (β := Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ)
          (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ))) V) r1b).trans
      (Matrix.mul_one (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ)))))
  exact (congrArg (fun U : Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _)))
      (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ =>
      HMul.hMul (α := Matrix (TyY ((cellWv Y ⊗ 𝟙_ _) ⊗ (cellW Y ⊗ 𝟙_ _)))
        (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ)
        (β := Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _)))
          (TyY (((cellWv Y ⊗ 𝟙_ _) ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ) U
          (pairReadAll Y (((ρ_ (cellWv Y)).hom ▷ (H ⊗ H)) ▷ (cellW Y ⊗ 𝟙_ _)))) q2).trans
    ((congrArg (fun V : Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y))
      (TyY (((cellWv Y ⊗ 𝟙_ _) ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ =>
      HMul.hMul (α := Matrix (TyY (cellWv Y ⊗ cellW Y)) (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)) ℂ)
        (β := Matrix (TyY ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y))
          (TyY (((cellWv Y ⊗ 𝟙_ _) ⊗ (H ⊗ H)) ⊗ (cellW Y ⊗ 𝟙_ _))) ℂ)
          (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ))) V) r1a).trans
      (Matrix.mul_one (pairReadAll Y (Chains.midTensor (cellLegR Y χ) (cellLegL Y χ)))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
