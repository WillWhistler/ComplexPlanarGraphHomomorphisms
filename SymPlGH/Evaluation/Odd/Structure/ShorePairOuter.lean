module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairData
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreLeftSquare
public import SymPlGH.Evaluation.Odd.Structure.ShoreOppFixed
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorSource
public import SymPlGH.Evaluation.Odd.Structure.ShoreCornerAt
public import SymPlGH.Evaluation.Odd.Structure.ChartIdentity

/-!
# The two shores of the matrices of a support pair (Lemma 15.16)

Lemma 15.16, Theorem 15.11, at the matrices `M : ShoreMatrices` of a support pair of a cyclic datum with
finite raw type, on the outer code family:

* `ShoreMatrices.mirrorData`: the mirror shore `M.rightSide` on the carriers of the left shore `M.leftSide`;
* `ShoreMatrices.toPair`: **the two shores of the support pair** (`ShorePair`), with the readers and the corner data of
  both shores, the source identification `H`, `conj H` of the mirror wire with the wire, the coproducts of `A_R`, the
  conjugate chart `G'_L`, the chart identity `G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y`, and the facts of the outer codes at
  their copied points; its left shore is `M.leftSide`, its mirror shore `M.rightSide` and its normalized source the
  normalized source of the core, on the nose.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The mirror shore of the matrices on the carriers of the left shore** (Lemma 15.16). -/
def mirrorData : (M.leftSide.withS true rfl).Mirror where
  S := M.rightSide.S
  classes := M.rightSide.classes
  card_mul := M.rightSide.card_mul
  D := M.rightSide.D
  W := M.rightSide.W
  Wv := M.rightSide.Wv
  D_magic := M.rightSide.D_magic
  D_rowUnit := M.rightSide.D_rowUnit
  D_lit := M.rightSide.D_lit
  D_opp := M.rightSide.D_opp
  N_opp := M.rightSide.N_opp
  r := M.rightSide.r
  sm := M.rightSide.sm
  u := M.rightSide.u
  r_hom := M.rightSide.r_hom
  s_hom := M.rightSide.s_hom
  u_hom := M.rightSide.u_hom
  laws := M.rightSide.laws
  hostMul_hom := M.rightSide.hostMul_hom
  host_sdf := M.rightSide.host_sdf
  host_rowUnit := M.rightSide.host_rowUnit
  host_point := M.rightSide.host_point
  g := M.rightSide.g
  chart_hom := M.rightSide.chart_hom
  chart_iso := M.rightSide.chart_iso
  chart_mul := M.rightSide.chart_mul
  chart_unit := M.rightSide.chart_unit
  scale_ne := M.rightSide.scale_ne
  scale_normSq := M.rightSide.scale_normSq
  cap_hom := M.rightSide.cap_hom
  cup_hom := M.rightSide.cup_hom
  trace_W := M.rightSide.trace_W
  trace_E := M.rightSide.trace_E
  diag_W := M.rightSide.diag_W
  diag_N := M.rightSide.diag_N
  rightAct_hom := M.rightSide.rightAct_hom
  leftAct_hom := M.rightSide.leftAct_hom
  w := M.rightSide.w
  w_literal := M.rightSide.w_literal
  w_norm := M.rightSide.w_norm
  t := M.rightSide.t
  t_hom := M.rightSide.t_hom
  chart_t := M.rightSide.chart_t
  t_keep := M.rightSide.t_keep

/-- **The two shores of the matrices of a support pair** (Lemma 15.16). -/
def toPair : ShorePair (outerCodeFamily _ _ M.hL M.hR) (fun b => b) M.pt q where
  left := M.leftSide
  left_s := rfl
  mirror := M.mirrorData
  leftOpp := M.leftOpp
  leftCorner := M.leftCorner
  rightOpp := M.rightOpp
  rightCorner := M.rightCorner
  src := core D.presentation
  src_hom := M.srcR1_hom
  srcv_hom := M.srcRv_hom
  src_unitary := M.srcScale_iso
  src_counitary := M.srcScale_coiso
  src_seed := M.core_mul_wR
  copyWWv_hom := M.copyR1Rv_hom
  copyWvW_hom := M.copyRvR1_hom
  gc := outerChartL ((core D.presentation).map star) (fineIncidence charts.right)
  gc_iso := M.conjChart_isometry
  gc_unit := M.conjChart_onesCol
  trace_Ev := M.trace_LvL1
  chart_curry := M.outerChartL_eq_curry
  W_leftBlock_out_offDiag := M.L1_leftBlock_out_offDiag
  Wv_leftBlock_out_offDiag := M.Lv_leftBlock_out_offDiag
  W_rightBlock_out_diag := M.L1_rightBlock_out_diag
  Wv_rightBlock_out_diag := M.Lv_rightBlock_out_diag
  conjU_W_rightBlock_offDiag := M.conjU_L1_rightBlock_offDiag
  conjU_W_leftBlock_diag := M.conjU_L1_leftBlock_diag
  conjUbar_Wv_rightBlock_offDiag := M.conjUbar_Lv_rightBlock_offDiag
  conjUbar_Wv_leftBlock_diag := M.conjUbar_Lv_leftBlock_diag
  trace_W_cellBlocks := M.trace_L1_cellBlocks
  trace_W_cellReaders := M.trace_L1_cellReaders

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
