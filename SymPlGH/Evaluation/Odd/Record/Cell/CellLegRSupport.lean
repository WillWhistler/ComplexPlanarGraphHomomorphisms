module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right leg of a chart landing in the cut, read at the cell (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Lemma 15.16.

For an actual chart `χ : H → W Wᵛ` whose realization is fixed by the position of the cell on `W`, the chart reads as
zero at every point pair but the copied one (`cellPtRead_cut`), so its right leg `cellLegR χ`, cut to the copied point
pair past `Wᵛ`, is `R_(t, a) = B_(t₀ t) B_(t₀ t) X_a B_(t₀ t)` (`cellMidR_legR_of_cut`), `B` the blocks of the passage
of the pins through `Wᵛ` and `X_a` the chart at the copied point pair with its first letter turned
(`cellLegRChart`). This is the premise `hR` of `cellPinAct_of_legSupport`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.CRY Notation.CRc Notation.EDagY

/-- A reindexed product of four square matrices is the product of the reindexed factors. -/
theorem submatrix_mul_four {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (A B X Cm : Matrix β β ℂ) :
    (A * (B * (X * Cm))).submatrix e e =
      A.submatrix e e * (B.submatrix e e * (X.submatrix e e * Cm.submatrix e e)) := by
  simp only [Matrix.submatrix_mul_equiv]

/-- **The chart at the copied point pair with its first letter turned**, on `Fin q`. -/
abbrev cellLegRChart {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (a : Fine.wordTy (YB) ((CBaseY) H)) : Matrix (Fin q) (Fin q) ℂ :=
  ((cellPtRead Y).chartAt χ (Equiv.refl (Fin q × Unit)) (cellPairPt S) a).submatrix
    (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm

/-- **The evaluation of `Wᵛ W` read at the points** is the coordinate pairing at equal points. -/
theorem cellPtRead_rd_capWvW (s s' : oneSlotPt S) (o : Unit)
    (v : Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))) :
    (cellPtRead Y).rd (cellCapWvW Y) (s, o) (s', v) =
      if s = s' ∧ (Equiv.refl (Fin q × Unit)) ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).1 =
        ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).2 then 1 else 0 := by
  have hv : v = (cellAppendEquiv Y (cellWv Y) (cellW Y)).symm
      ((((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1, ()), (((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1,
        ())) := (Equiv.symm_apply_apply _ v).symm
  have h := pairReadAll_cellCapWvW Y s' s ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1
    ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1
  change pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCupW Y)) (s, o) (s', v) = _
  conv_lhs => rw [hv]
  refine h.trans (if_congr ?_ rfl rfl)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, Prod.ext h2 rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, congrArg Prod.fst h2⟩

/-- **The left unitor of `Wᵛ` read at the points** is the identity of the coordinates. -/
theorem cellPtRead_rd_leftUnitor_Wv (u : (cellPtRead Y).Pt × (cellPtRead Y).ι (cellWv Y))
    (w : (cellPtRead Y).Pt × (cellPtRead Y).ι (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ cellWv Y)) :
    (cellPtRead Y).rd (λ_ (cellWv Y)).hom u w =
      if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) w.2).2 then 1
        else 0 := by
  have hWv : cellWireWords Y (cellWv Y) := rfl
  exact (cellPtRead Y).rd_leftUnitor_hom_of_inv (X := cellWv Y)
    (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).leftUnitor_mem _)
    (fun u w => (congrFun (congrFun (pairReadAll_id_wire Y hWv) u) w).trans Matrix.one_apply)
    (fun u w => (congrFun (congrFun (pairReadAll_leftUnitor_inv Y hWv) u) w).trans
      ((Matrix.one_apply).trans (if_congr Prod.ext_iff rfl rfl))) () (fun _ => rfl) u w

/-- **The position of the cell on `Wᵛ` read at a point** is the cut of the points reached past `Wᵛ` at `t₀`. -/
theorem cellPtRead_rd_posR (t : oneSlotPt S) (y y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    (cellPtRead Y).rd (cellPosR Y) (t, y) (t, y') = (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t y y' :=
  pairReadAll_cellPosR Y t t y y'

/-- The passage of the points through `Wᵛ` has the blocks of a magic unitary. -/
theorem cellPtRead_pass_Wv_magic : CheckerboardBlockProjections ((cellPtRead Y).pass (cellWv Y)) := by
  change CheckerboardBlockProjections (cellPairPassMat Y (cellWv Y))
  rw [cellPairPassMat_eq_pairPassage]
  exact pairPassage_magic _

/-- The right leg of a chart is the chart beside `Wᵛ`, the associator, the cap beside `Wᵛ`, the
    left unitor and the position map. -/
theorem cellLegR_eq {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    cellLegR Y χ = (cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫
      (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom ≫ cellPosR Y := rfl

/-- **The cut right leg of a chart landing in the cut, read at the points** (Lemma 15.17):
`R_(t, a) = Q_t Q_t X_a Q_t` with `Q_t` the cut past `Wᵛ` at `t₀`. -/
theorem cellCutRAct_legR_of_cut {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (t : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) H)) :
    (cellPtRead Y).cutRAct (cellLegR Y χ) (cellPairPt S) (t, a) =
      passageBlock ((cellPtRead Y).pass (cellWv Y)) (cellPairPt S) t *
        (passageBlock ((cellPtRead Y).pass (cellWv Y)) (cellPairPt S) t *
          ((cellPtRead Y).chartAt χ (Equiv.refl (Fin q × Unit)) (cellPairPt S) a *
            passageBlock ((cellPtRead Y).pass (cellWv Y)) (cellPairPt S) t)) := by
  have e := (cellPtRead Y).cutRAct_legR_of_support (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hχ
    (cellCapWvW_actual Y) ((EActY).leftUnitor_mem _) (cellPosR_actual Y) (Equiv.refl (Fin q × Unit))
    (cellPairPt S) () (fun _ => rfl)
    (fun s s' o v => (cellPtRead_rd_capWvW Y s s' o v).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (cellPtRead_rd_leftUnitor_Wv Y u w).trans (if_congr Iff.rfl rfl rfl))
    (cellPtRead_rd_posR Y) (cellPtRead_cut Y hχ hzχ) t a
  have hQ := (cellPtRead Y).passCut_eq_passageBlock (cellPtRead_pass_Wv_magic Y) (cellPairPt S) t
  rw [hQ] at e
  rw [cellLegR_eq]
  exact e

/-- **The right leg of a chart landing in the cut, cut to the copied point pair** (Lemma 15.17):
`R_(t, a) = B_(t₀ t) B_(t₀ t) X_a B_(t₀ t)`. -/
theorem cellMidR_legR_of_cut {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (t : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) H)) :
    cellMidR Y (cellLegR Y χ) (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y χ a * cellWvPinBlock Y (cellPairPt S) t)) := by
  have e2 : cellMidR Y (cellLegR Y χ) (t, a) = ((cellPtRead Y).cutRAct (cellLegR Y χ) (cellPairPt S) (t, a)).submatrix
      (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm := rfl
  rw [e2, cellCutRAct_legR_of_cut Y hχ hzχ t a]
  exact submatrix_mul_four (cellWireLetterEquiv Y true).symm _ _ _ _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
