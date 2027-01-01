module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPinSum
public import SymPlGH.Evaluation.Odd.Codes.ChartStarBlocksSum
public import SymPlGH.Evaluation.Odd.Codes.KronLegAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint law of the right leg of the chart of the host letters, and the product law (Lemma 15.17)

See Lemma 15.17.

The chart `χ` of the host letters on the wire twin `X` is fixed by the position on the right (`jHostChartW_posR`), so
its columns at the copied point pair `t₀` are fixed by the sum `Σ_s P_s V Q_sᵀ` of the dual blocks of `W`, `Wᵛ`
(`jChartCol_sum`), and so are their exchanged conjugates (`jHostChartW_literal`). The `*`-law
`Ω (W Wᵛ ◁ χ†) = ĉ_X (χ ▷ X)` (`jHostChartW_cup`) read at `t₀` gives

* `jHostChartW_star`: **`conj χ((x, x') | b) = Σ_b' ĉ(b', b) χ((x', x) | b')`**;
* `cellMidR_jHostChartW_adjoint`: **`R_aᴴ = Σ_a' ĉ(a', a) R_a'`** for the right leg cut to `t₀`
  (`R_a = B B X_a B`, `B` the block of `Wᵛ` at `t₀`);
* `cellJLegs_adjoint`: **`(R_a ⊗ L_b)ᴴ = Σ_(a', b') ĉ(a', a) (Q ĉ)(b, b') R_a' ⊗ L_b'`**, the premise `hAd` of
  `coordPointAct_gram_eq_act` with `c₁(a', a) = ĉ(a', a)` and `c₂(b', b) = (Q ĉ)(b, b')`, both in the planar
  orientation of the cup.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2
  Notation.YB Notation.CBaseY Notation.posY Notation.EDagY Notation.URealY_2 Notation.LiftsY_2 Notation.FixY_2
  Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2 Notation.sY Notation.dB Notation.AWY Notation.CrossEY
  Notation.MuCY Notation.UReal Notation.inclTF SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters
  Notation.XW Notation.U₀Y Notation.AlphY

/-- **The chart of the host letters on the wire twin is fixed by the position on the right of `Wᵛ`.** -/
theorem jHostChartW_posR : Y.jHostChartW ≫ (cellW Y ◁ cellPosR Y) = Y.jHostChartW := by
  apply InducedCategory.hom_ext
  change Y.jHostChartW.hom ≫ (_ ◁ ract (PosEY) _) = _
  rw [← ract_tensor]
  exact jHostChartW_ract Y

/-- The column of the chart of the host letters on the wire twin at `t₀`, as a matrix of the two letters. -/
abbrev jChartCol (h : Fine.wordTy (YB) ((CBaseY) (XW))) : Matrix (Fin q × Unit) (Fin q × Unit) ℂ :=
  Matrix.of fun y₁ y₂ => pairReadAll Y Y.jHostChartW
    (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) y₁ y₂) (cellPairPt S, h)

set_option maxHeartbeats 3200000 in
/-- **The right cut on the columns**: `V = Σ_s P_s V Q_sᵀ` entrywise. -/
theorem jChartCol_posR (h : Fine.wordTy (YB) ((CBaseY) (XW))) (z₁ z₂ : Fin q × Unit) : Y.jChartCol h z₁ z₂ =
      ∑ y₁, ∑ y₂, (∑ s, Y.blockW s z₁ y₁ * Y.blockWv s z₂ y₂) * Y.jChartCol h y₁ y₂ := by
  have hχ := jHostChartW_actual Y
  have hR : (cellW Y ◁ cellPosR Y).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ (cellPosR_actual Y)
  have hW : (cellPtRead Y).wire (cellW Y) := rfl
  have e := (congrArg (pairReadAll Y) (Y.jHostChartW_posR)).symm
  have e2 := (cellPtRead Y).rd_comp_pt hχ hR (cellPairPt S) ((cellPtRead Y).pt (cellW Y) (cellWv Y) z₁ z₂) h
  change pairReadAll Y (Y.jHostChartW ≫ (cellW Y ◁ cellPosR Y)) _ _ = _ at e2
  rw [← e] at e2
  change pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) z₁ z₂)
    (cellPairPt S, h) = _
  refine e2.trans ?_
  rw [(cellPtRead Y).sum_tens (cellW Y) (cellWv Y)]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  refine congrArg (· * _) ?_
  rw [(cellPtRead Y).rd_whiskerLeft_diag hW (cellPosR_actual Y)]
  change ∑ z, ∑ s, star (cellPairPassMat Y (cellW Y) (z, s) (cellPairPt S, z₁)) *
    pairReadAll Y (cellPosR Y) (s, z₂) (s, y₂) * cellPairPassMat Y (cellW Y) (z, s) (cellPairPt S, y₁) = _
  simp only [pairReadAll_cellPosR,
    SymPlGH.Evaluation.Odd.Codes.sum_star_pass_mul (cellPairPassMat_checkerboard Y (cellWv Y))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show Y.blockW s z₁ y₁ = ∑ z, star (cellPairPassMat Y (cellW Y) (z, s) (cellPairPt S, z₁)) *
      cellPairPassMat Y (cellW Y) (z, s) (cellPairPt S, y₁) from
    (SymPlGH.Evaluation.Odd.Codes.sum_star_pass_mul (cellPairPassMat_checkerboard Y (cellW Y)) s (cellPairPt S)
      z₁ y₁).symm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by rw [mul_right_comm]; rfl

/-- **The columns of the chart are fixed by the sum of the dual blocks**: `Σ_s P_s V Q_sᵀ = V`. -/
theorem jChartCol_sum (h : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ s, Y.blockW s * Y.jChartCol h * (Y.blockWv s)ᵀ = Y.jChartCol h := by
  ext z₁ z₂
  rw [SymPlGH.Evaluation.Odd.Codes.sum_blocks_apply]
  exact (Y.jChartCol_posR h z₁ z₂).symm

set_option maxHeartbeats 3200000 in
/-- **The exchanged conjugate columns of the chart pass `W Wᵛ` literally at `t₀`** (the premise `hlit` of
`rd_chart_star_of_cup`). -/
theorem jHostChartW_literal (X : Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ cellWv Y)))
    (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ Y', ∑ z, star (cellPairPassMat Y (cellW Y ⊗ cellWv Y) (z, cellPairPt S) (cellPairPt S, X)) *
      star (pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y)
        ((cellPtRead Y).tens (cellW Y) (cellWv Y) Y').2 ((cellPtRead Y).tens (cellW Y) (cellWv Y) Y').1)
        (cellPairPt S, b)) * cellPairPassMat Y (cellW Y ⊗ cellWv Y) (z, cellPairPt S) (cellPairPt S, Y') =
    star (pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y)
        ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).2 ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).1)
        (cellPairPt S, b)) := by
  have hX : X = (cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).1
      ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).2 := by simp [PtRead.pt]
  have hlit := SymPlGH.Evaluation.Odd.Codes.sum_blocks_conjTranspose_of_sum Y.blockW Y.blockWv
    Y.blockW_eq_transpose Y.blockWv_herm (Y.jChartCol b) (Y.jChartCol_sum b)
  have hl := congrFun (congrFun hlit ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).1)
    ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).2
  rw [SymPlGH.Evaluation.Odd.Codes.sum_blocks_apply] at hl
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at hl
  rw [← hl, (cellPtRead Y).sum_tens (cellW Y) (cellWv Y)]
  refine Finset.sum_congr rfl fun Y₁ _ => Finset.sum_congr rfl fun Y₂ _ => ?_
  simp only [PtRead.tens_pt]
  have hB : ∑ z, star (cellPairPassMat Y (cellW Y ⊗ cellWv Y) (z, cellPairPt S) (cellPairPt S, X)) *
      cellPairPassMat Y (cellW Y ⊗ cellWv Y) (z, cellPairPt S) (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y)
        Y₁ Y₂) = ∑ s, Y.blockW s ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).1 Y₁ *
          Y.blockWv s ((cellPtRead Y).tens (cellW Y) (cellWv Y) X).2 Y₂ := by
    rw [SymPlGH.Evaluation.Odd.Codes.sum_star_pass_mul (cellPairPassMat_checkerboard Y (cellW Y ⊗ cellWv Y))]
    conv_lhs => rw [hX]
    exact Y.cellPassWWv_apply _ _ _ _
  rw [← hB, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

set_option maxHeartbeats 1600000 in
/-- **The `*`-law of the chart of the host letters on the wire twin read at the copied point pair** (Lemma 15.17):
`conj χ((x, x') | b) = Σ_b' ĉ(b', b) χ((x', x) | b')`. -/
theorem jHostChartW_star (x x' : Fin q × Unit) (b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    star (pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x x')
      (cellPairPt S, b)) =
      ∑ b', Y.cellJCupWRead b' b * pairReadAll Y Y.jHostChartW
        (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' x) (cellPairPt S, b') := by
  have hχ := jHostChartW_actual Y
  have hadj : ∀ u w, pairReadAll Y ((AWY).adjoint Y.jHostChartW) u w =
      star (pairReadAll Y Y.jHostChartW w u) := fun u w => by
    rw [pairReadAll_adjoint Y hχ, Matrix.conjTranspose_apply]
  have h := (cellPtRead Y).rd_chart_star_of_cup (A := cellW Y ⊗ cellWv Y)
    (H := XW) (χ := Y.jHostChartW) (χ' := (AWY).adjoint Y.jHostChartW)
    (Ω := cellNestAW Y) (Ω₀ := Y.cellJCupW) ((cellPtRead Y).wire_tensor
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl))
    ((EActY).adjoint_mem hχ) hadj
    (cellNestAW_actual Y) (Y.jHostChartW_cup) (cellPairPt S) () 1
    ((cellPtRead Y).swapPt Y.wwvE)
    (fun Y₁ Y₂ => (Y.cellNestAW_read (cellPairPt S) Y₁ Y₂)) (fun s hs y h => Y.jHostChartW_offPin s hs y h)
    (fun X b' => Y.jHostChartW_literal X b') Y.cellJCupWRead
    (fun X b' => (cellPtRead Y).rd_cup_whiskerRight (A := cellW Y ⊗ cellWv Y) (H := XW)
      (jRealWord_pair_wire Y) hχ Y.cellJCupW_actual
      (cellPairPt S) () X b')
    ((cellPtRead Y).pt (cellW Y) (cellWv Y) x' x) b
  simp only [PtRead.swapPt, PtRead.tens_pt, wwvE, Equiv.refl_apply, Equiv.refl_symm, one_mul] at h
  refine h.trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 1600000 in
/-- **The chart matrices of the right leg have the adjoint law**: `X_aᴴ = Σ_a' ĉ(a', a) X_a'`. -/
theorem cellLegRChart_jHostChartW_adjoint (a : Fine.wordTy (YB) ((CBaseY) (XW))) :
    (cellLegRChart Y Y.jHostChartW a)ᴴ = ∑ a', Y.cellJCupWRead a' a • cellLegRChart Y Y.jHostChartW a' := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    PtRead.chartAt, Equiv.refl_apply]
  exact Y.jHostChartW_star _ _ a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
