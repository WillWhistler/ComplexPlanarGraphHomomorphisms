module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned chart of the twisted vacuum is block-diagonal for the junction blocks (Lemmas 15.16 and 15.17)

Lemma 15.16 (the chart of the fine host lands in `⊕_c z_c End(z_c V)`), Lemma 15.17 (reading the diagonal at the
common reference: `κ(j_i ⊗ x) = x p_i`), Section 15.

The chart `χ` of the twisted vacuum is cut at its output by the position at the right end of `W Wᵛ`
(as `hostChartU_cutR`), so each of its columns at the copied pair, its first letter turned, is block-diagonal for the
junction blocks `Q_s = B_(t₀ s)` of the passage of the pins through `Wᵛ` (`hostChartU_chart_block_diag`). Hence the
turned chart `X(c) = Σ_a c(t₀, a) X_a` of every column `c` of the host word is the sum of its compressions at the
pins (`turnChart_eq_sum_compress`), and it is `Σ_t μ_t Q_t` as soon as each compression is `μ_t Q_t`
(`turnChart_eq_sum_of_pins`): the turned chart of a block unit is the sum of the junction blocks of the pins at which
it acts by the identity, and the premise `hcopy` of `hchart_of_copySpan` follows from the pin compressions of the
copies alone.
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

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {P n : Type} [Fintype P] [DecidableEq P] [Fintype n] [DecidableEq n]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.YB Notation.EActY Notation.CBaseY Notation.ExtCY_2 Notation.HostY Notation.UReal
  Notation.inclTF Notation.IY

/-- The chart of the twisted vacuum is cut at its output by the right action of the position. -/
theorem hostChartU_cutRight : hostChartU Y ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = hostChartU Y := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  have hL : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL :=
    (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((IY) ≫ ·) (jHostChartW_cutR Y)).trans e))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hL)

/-- **Each column of the chart of the twisted vacuum at the copied pair is block-diagonal for the junction blocks**
(Lemma 15.16): `Σ_s Q_s X_a Q_s = X_a`, the chart being cut by the position at the right end of `W Wᵛ`. -/
theorem hostChartU_chart_block_diag (a : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    ∑ s, cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y (hostChartU Y) a *
        cellWvPinBlock Y (cellPairPt S) s = cellLegRChart Y (hostChartU Y) a := by
  have hW : (cellPtRead Y).wire (cellW Y) := rfl
  have hri : (ρ_ (cellWv Y)).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have he : (unitRight (cellPosAW Y) (cellWv Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hfixχ : hostChartU Y ≫ (cellW Y ◁ unitRight (cellPosAW Y) (cellWv Y)) = hostChartU Y :=
    (congrArg (hostChartU Y ≫ ·) (unitRight_tensor (cellPosAW Y) (cellW Y) (cellWv Y)).symm).trans
      (hostChartU_cutRight Y)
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
  have gen := (cellPtRead Y).chartAt_block_diag hW (hostChartU_actual Y) he hca
    (cellPosAW_actual Y) hfixχ hfixc (cellPairPt S) ()
    (fun o' => (pairReadAll_cellPosAW Y (cellPairPt S) (cellPairPt S) () o').trans (by cases o'; simp))
    (Equiv.refl (Fin q × Unit)) hcap (cellPairPassMat_magic Y (cellW Y)) (cellPairPassMat_magic Y (cellWv Y))
    (rd_unitRight_cellPosAW_wv Y) a
  ext i j
  have h := congrFun (congrFun gen ((cellWireLetterEquiv Y true).symm i)) ((cellWireLetterEquiv Y true).symm j)
  rw [Matrix.sum_apply] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h
  show ((passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) s).submatrix (cellWireLetterEquiv Y true).symm
      (cellWireLetterEquiv Y true).symm * ((cellPtRead Y).chartAt (hostChartU Y) (Equiv.refl (Fin q × Unit))
        (cellPairPt S) a).submatrix (cellWireLetterEquiv Y true).symm (cellWireLetterEquiv Y true).symm *
      (passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) s).submatrix (cellWireLetterEquiv Y true).symm
        (cellWireLetterEquiv Y true).symm) i j = _
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (cellWireLetterEquiv Y true).symm _ _ (fun k => ?_)
  refine congrArg (· * _) ?_
  exact Fintype.sum_equiv (cellWireLetterEquiv Y true).symm _ _ (fun k' => rfl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
