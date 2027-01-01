module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinPieceLand
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A left action on the letter `d` of the host moved to `Wᵛ`, with the same pinned readings (Lemma 15.17)

See Lemmas 15.17 and 13.25.

The letters of the host are `d = Wᵛ ⊗ 𝟙` and `dᵛ = W ⊗ 𝟙`. A left action `A` of a word `B` on `d` moved to `Wᵛ` by the
right unitor, `A' = (B ◁ ρ⁻¹) ≫ A ≫ ρ` (`RNatCell.cellUnitorActL`), whiskered by `W`, is the whiskered action
`α⁻¹ ≫ (A ▷ dᵛ)` conjugated by the unitors of `d ⊗ dᵛ` (`assocInv_whiskerRight_conj`). The unitors read as `1` on the
base words, and `B` whiskered on them reads as its identity, so the two whiskered actions have the same readings at
the pair of slots (`RNatCell.pairReadAll_assocInv_cellUnitorActL`): the pinned blocks of an action on `d ⊗ dᵛ` are
those of an action on `Wᵛ ⊗ W`, where the laws of the cell are stated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY


/-- **A left action on the letter `d = Wᵛ ⊗ 𝟙` of the host moved to `Wᵛ`** by the right unitor. -/
def cellUnitorActL {B : Detectors.Alpha.AWords (LObjY)}
    (A : B ⊗ wireListWord Y [true] ⟶ wireListWord Y [true]) : B ⊗ cellWv Y ⟶ cellWv Y :=
  (B ◁ (ρ_ (cellWv Y)).inv) ≫ A ≫ (ρ_ (cellWv Y)).hom

set_option maxHeartbeats 1600000 in
/-- The right unitor of `Wᵛ`, its inverse, and those of `W`, read as `1` (helper facts at the two letters). -/
theorem pairReadAll_rho_cellWvW :
    pairReadAll Y (ρ_ (cellWv Y)).inv = (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ) ∧
      pairReadAll Y (ρ_ (cellW Y)).inv = (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) ∧
      pairReadAll Y (ρ_ (cellWv Y)).hom = (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ) ∧
      pairReadAll Y (ρ_ (cellW Y)).hom = (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) := by
  have hv : pairReadAll Y (ρ_ (cellWv Y)).hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ) := by
    rw [pairReadAll_rightUnitor_hom Y (show cellWireWords Y (cellWv Y) from rfl)]
    exact Matrix.submatrix_id_id _
  have hw : pairReadAll Y (ρ_ (cellW Y)).hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) := by
    rw [pairReadAll_rightUnitor_hom Y (show cellWireWords Y (cellW Y) from rfl)]
    exact Matrix.submatrix_id_id _
  have iv : pairReadAll Y (ρ_ (cellWv Y)).inv =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ) := by
    have hi : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual :=
      ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))
    have hh : (ρ_ (cellWv Y)).hom.hom ∈ (EActY).actual :=
      (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y))
    have h := pairReadAll_comp Y hi hh
    rw [Iso.inv_hom_id, pairReadAll_id_wire Y (show cellWireWords Y (cellWv Y) from rfl), hv] at h
    exact (Matrix.one_mul _).symm.trans h.symm
  have iw : pairReadAll Y (ρ_ (cellW Y)).inv =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) := by
    have hi : (ρ_ (cellW Y)).inv.hom ∈ (EActY).actual :=
      ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellW Y))
    have hh : (ρ_ (cellW Y)).hom.hom ∈ (EActY).actual :=
      (EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))
    have h := pairReadAll_comp Y hi hh
    rw [Iso.inv_hom_id, pairReadAll_id_wire Y (show cellWireWords Y (cellW Y) from rfl), hw] at h
    exact (Matrix.one_mul _).symm.trans h.symm
  exact ⟨iv, iw, hv, hw⟩

set_option maxHeartbeats 1600000 in
/-- The tensor product of the inverse right unitors of `Wᵛ` and `W` reads as `1`. -/
theorem pairReadAll_rho_tensor_inv :
    pairReadAll Y ((ρ_ (cellWv Y)).inv ⊗ₘ (ρ_ (cellW Y)).inv) =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))) ℂ) := by
  obtain ⟨iv, iw, -, -⟩ := pairReadAll_rho_cellWvW Y
  have h1 : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual :=
    ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))
  have h2 : (ρ_ (cellW Y)).inv.hom ∈ (EActY).actual :=
    ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellW Y))
  have t := pairReadAll_tensorHom Y h1 h2
  have r : ltensorMat (cellPairPassMat Y (cellWv Y ⊗ 𝟙_ _)) (pairReadAll Y (ρ_ (cellW Y)).inv) *
      rtensorMat (pairReadAll Y (ρ_ (cellWv Y)).inv) (Fine.wordTy (YB) ((CBaseY) (cellW Y))) =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y))))
          (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)))) ℂ) := by
    have e := congrArg₂ (fun (M : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) (N : Matrix (oneSlotPt S × Fine.wordTy (YB)
            ((CBaseY) (cellWv Y ⊗ 𝟙_ _))) (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ) =>
        ltensorMat (cellPairPassMat Y (cellWv Y ⊗ 𝟙_ _)) M *
          rtensorMat N (Fine.wordTy (YB) ((CBaseY) (cellW Y)))) iw iv
    refine e.trans ?_
    rw [Fine.ltensorMat_one _ (cellPairPassMat_unitary' Y (cellWv Y ⊗ 𝟙_ _))]
    exact (Matrix.one_mul _).trans Fine.rtensorMat_one
  have t' := t.trans r
  ext ⟨a, x⟩ ⟨b, y⟩
  have e := congrFun (congrFun t' (a, cellAppendEquiv Y (cellWv Y ⊗ 𝟙_ _) (cellW Y ⊗ 𝟙_ _) x))
    (b, cellAppendEquiv Y (cellWv Y) (cellW Y) y)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.symm_apply_apply] at e
  rw [e, show cellAppendEquiv Y (cellWv Y ⊗ 𝟙_ _) (cellW Y ⊗ 𝟙_ _) x = cellAppendEquiv Y (cellWv Y) (cellW Y) x
    from rfl]
  by_cases hxy : (a, x) = (b, y)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
  · have h' : (a, cellAppendEquiv Y (cellWv Y) (cellW Y) x) ≠ (b, cellAppendEquiv Y (cellWv Y) (cellW Y) y) :=
      fun hh => hxy (Prod.ext (Prod.mk.inj hh).1 ((cellAppendEquiv Y (cellWv Y) (cellW Y)).injective
        (Prod.mk.inj hh).2))
    exact (Matrix.one_apply_ne h').trans (Matrix.one_apply_ne hxy).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
