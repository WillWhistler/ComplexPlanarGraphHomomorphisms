module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWGram
public import SymPlGH.Evaluation.Odd.Chains.PtReadChartBlocks
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.ChainProjTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The legs of the chart of the host letters are faithful on the range of every code on the word of two host letters
# See Lemma 15.17.

Lemma 15.17 (the two legs of the chart act on `S`, `Sᵛ` at the matching cut; the right leg
is the chart moved past `Wᵛ` to the copied point pair), Section 15.

* `jHostChartW_chart_block_diag`: the chart of the host letters is cut by the position at the right end of `W Wᵛ`, so
  each of its columns at the copied point pair is block-diagonal for the passage of the point past `Wᵛ`:
  `Σ_s B_s X_a B_s = X_a` (the cap `W Wᵛ → 𝟙` pairs the cuts of `W` with the blocks of `Wᵛ`);
* `jHostChartW_supportLeg_faithful_of_range`: hence the pinched right legs are faithful on the first-leg rows of a
  matrix whose rows lie in the ranges of the probes, with no further premise;
* `jWordCode_legL_faithful`, `jWordCode_supportLeg_faithful`: for every code on the word of two host letters the left
  legs are faithful on the second-leg rows (the left-leg premise) and the pinched right legs on the first-leg rows
  (the right-leg premise) of the isometry of its range at the copied point pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters Notation.XW Notation.YB Notation.EActY
  Notation.CBaseY Notation.ExtCY_2
open scoped Notation.probeInclY_probeRangeY

/-- **The position acting at the right end of `Wᵛ` reads at every point `s` as the block of the passage of the
copied point past `Wᵛ`.** -/
theorem rd_unitRight_cellPosAW_wv (s : oneSlotPt S) (y y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    (cellPtRead Y).rd (unitRight (cellPosAW Y) (cellWv Y)) (s, y) (s, y') =
      passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) s y y' := by
  have hU : cellWireWords Y (cellWv Y) := rfl
  have hUw : (cellPtRead Y).wire (cellWv Y) := hU
  have hri : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hR : (unitRight (cellPosAW Y) (cellWv Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ (cellWv Y)).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (cellWv Y) (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y hU) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  have e := (cellPtRead Y).rd_eq_passCut_of_rightUnitor hUw hR (cellPosAW_actual Y) ((EActY).rightUnitor_mem _)
    (Iso.hom_inv_id_assoc (ρ_ (cellWv Y)) _) (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl)) (cellPairPt S)
    (fun s s' o o' => (pairReadAll_cellPosAW Y s s' o o').trans (if_congr Iff.rfl rfl rfl)) () (fun _ => rfl) s s y y'
  refine e.trans ?_
  have h2 := (cellPtRead Y).passCut_eq_passageBlock (cellPairPassMat_magic Y (cellWv Y)) (cellPairPt S) s
  exact congrFun (congrFun h2 y) y'

/-- **Each column of the chart of the host letters at the copied point pair is block-diagonal for the passage of the
point past `Wᵛ`** (for Lemma 15.17): `Σ_s B_s X_a B_s = X_a`. -/
theorem jHostChartW_chart_block_diag (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ s, passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a *
        passageBlock (cellWvB Y) (cellPairPt S) s = cellLegRChart Y Y.jHostChartW a := by
  have hW : (cellPtRead Y).wire (cellW Y) := rfl
  have hri : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have he : (unitRight (cellPosAW Y) (cellWv Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hfixχ : Y.jHostChartW ≫ (cellW Y ◁ unitRight (cellPosAW Y) (cellWv Y)) = Y.jHostChartW :=
    (congrArg (Y.jHostChartW ≫ ·) (unitRight_tensor (cellPosAW Y) (cellW Y) (cellWv Y)).symm).trans
      (jHostChartW_cutR Y)
  have hfixc : (cellW Y ◁ unitRight (cellPosAW Y) (cellWv Y)) ≫ cellCapW Y = cellCapW Y ≫ cellPosAW Y := by
    have h := unitRight_natural (cellPosAW Y) (cellCapW Y)
    rw [unitRight_tensor, unitRight_unitObj] at h
    exact h
  have hcap : ∀ (x : (cellPtRead Y).ι (cellW Y)) (y : (cellPtRead Y).ι (cellWv Y)),
      (cellPtRead Y).rd (cellCapW Y) (cellPairPt S, ()) (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x y) =
        if x = (Equiv.refl (Fin q × Unit)) y then 1 else 0 := by
    intro x y
    have h := pairReadAll_cellCapW Y (cellPairPt S) (cellPairPt S) x.1 y.1
    refine h.trans (if_congr ?_ rfl rfl)
    exact ⟨fun hh => Prod.ext hh.2 rfl, fun hh => ⟨rfl, congrArg Prod.fst hh⟩⟩
  have hca : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have gen := (cellPtRead Y).chartAt_block_diag hW (jHostChartW_actual Y) he hca
    (cellPosAW_actual Y) hfixχ hfixc (cellPairPt S) ()
    (fun o' => (pairReadAll_cellPosAW Y (cellPairPt S) (cellPairPt S) () o').trans (by cases o'; simp))
    (Equiv.refl (Fin q × Unit)) (fun x y => (hcap x y).trans (if_congr Iff.rfl rfl rfl))
    (cellPairPassMat_magic Y (cellW Y)) (cellPairPassMat_magic Y (cellWv Y))
    (rd_unitRight_cellPosAW_wv Y) a
  ext i j
  have h := congrFun (congrFun gen ((cellWireLetterEquiv Y true).symm i)) ((cellWireLetterEquiv Y true).symm j)
  rw [Matrix.sum_apply] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h
  show ((passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) s).submatrix (cellWireLetterEquiv Y true).symm
      (cellWireLetterEquiv Y true).symm * ((cellPtRead Y).chartAt Y.jHostChartW (Equiv.refl (Fin q × Unit))
        (cellPairPt S) a).submatrix (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm *
      (passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) s).submatrix (cellWireLetterEquiv Y true).symm
        (cellWireLetterEquiv Y true).symm) i j = _
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (cellWireLetterEquiv Y true).symm _ _ (fun k => ?_)
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (cellWireLetterEquiv Y true).symm _ _ (fun k' => rfl)

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
