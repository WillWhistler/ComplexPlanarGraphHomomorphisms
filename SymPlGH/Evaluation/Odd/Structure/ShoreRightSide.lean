module

public import SymPlGH.Evaluation.Odd.Structure.ShoreRightMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror shore as side data (Lemma 15.16)

Lemma 15.16 (the same steps on the other shore: the T-form of Corollary 15.10, the chart
`G_R'(e_μ ⊗ e_x) := b^(1/2) Q'_μ P_x`, the four-cycle `S'` and the self-passage `R_R`, and the source identification of
`W` with `F(V_(R,-1))`).

* `ShoreMatrices.rightSide`: **the mirror shore** as side data: the copied point of `O_L`, the fine carrier `D_R`, the
  host factor `A_L`, the mirror wire `V_(R,-1)`, its dual `V_(R,1)` and `N' = F(A_R)`, the S-host `R_R` (the conjugate
  of the right fine self-passage of the family), the T-form transit `S'` and `T'^*` with the conjugate T-form chart
  `G'`, the counts at the left point and the mirror seed `wR = q^(-1/2) Hᴴ w`;
* `ShoreMatrices.shorePackagesR`: **the packages of the mirror shore** on `W' = F(V_(R,-1))` at the left position of a
  left slot, from the constructions over a side (`ShoreSide`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The mirror shore** (Lemma 15.16) as side data. -/
abbrev rightSide : M.Side where
  flips := M.flips_pt
  s := false
  S := pair.leftSupport
  classes := ⟨charts.left.referenceClass⟩
  card_mul := OuterOpening.leftSupport_card_mul charts
  D := M.DR
  A := M.AL
  W := M.R1
  Wv := M.Rv
  N := M.AR
  D_magic := M.DR_magic
  D_rowUnit := M.DR_rowUnit
  A_magic := M.AL_magic
  A_rowUnit := M.AL_rowUnit
  N_magic := M.AR_magic
  N_rowUnit := M.AR_rowUnit
  D_lit a b := by
    rw [M.DR_false]
    exact coordinateCodeExchange_block a b
  D_opp y := (M.DR_rightBlock y).trans
    (by rw [show M.pt (!false) = charts.right.referenceClass from rfl]; split_ifs <;> rfl)
  N_opp y := (M.AR_rightBlock y).trans
    (by rw [show M.pt (!false) = charts.right.referenceClass from rfl]; split_ifs <;> rfl)
  r := (M.family.exchange true true).exchange.map star
  sm := transitS charts.left charts.leftForm M.hadamard.transpose
  u := (fourCycleS charts.left charts.leftForm M.hadamard.transpose)ᴴ
  r_hom := M.RR_hom
  s_hom := M.fourCycleR_hom
  u_hom := M.transitR_hom.adjoint
  laws := M.shostLawsR
  hostMul_hom := M.hostMulR_hom
  host_sdf := conjHostMul_specialDaggerFrobenius charts.left charts.leftForm M.hadamard.transpose
  host_rowUnit := M.hostR_rowUnit
  host_point y := (M.hostR_point y).trans
    (by rw [show M.pt false = charts.left.referenceClass from rfl]; split_ifs <;> rfl)
  g := outerChartL (core D.presentation)ᴴ (fineIncidence charts.left)
  chart_hom := M.chartR_hom
  chart_iso := M.chartR_iso
  chart_mul := conjChart_mul_hostMul charts.left charts.leftForm M.hadamard.transpose
  chart_unit := conjChart_mul_onesCol charts.left M.hadamard.transpose
  scale_ne := M.shoreScaleR_ne
  scale_normSq := M.shoreScaleR_normSq
  cap_hom := M.capR_hom
  cup_hom := M.cupR_hom
  trace_W b := by
    rw [M.R1_false]
    exact OuterOpening.trace_mirrorBlock charts M.hadamard C.entryPositive
      (pair.outerChargedPassage_dualLaws C finite charts).2.2.2 b _
  trace_E b := by
    have h : (passageBlock ((M.R1.tensor M.Rv).pass false) b charts.left.referenceClass).trace =
        (pair.leftSupport.card : ℂ) * Fintype.card (Fin q) := by
      rw [CodeFamily.Carrier.tensor_pass, M.R1_false, M.Rv_false]
      exact OuterOpening.trace_mirrorTensor_block charts M.hadamard C.entryPositive
        (pair.outerChargedPassage_dualLaws C finite charts).2.2.2 b _
    exact h.trans (by simp [Fintype.card_prod, Fintype.card_coe])
  diag_W := M.leftPosition_diag
  diag_N b y := by
    rw [M.AR_false, mul_zero]
    exact (congrArg star (MaskedDoubleHadamardForm.neutralBlock_diag charts.leftForm M.hadamard.transpose
      charts.left.referenceClass b y)).trans (by simp)
  rightAct_hom := M.rightActR_hom
  leftAct_hom := M.leftActR_hom
  w := M.wR
  w_literal := M.wR_literal
  w_norm := M.wR_norm
  t := M.seedHostR
  t_hom := M.seedHostR_hom
  chart_t := M.chart_seedHostR
  t_keep := M.seedHostR_keep

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
