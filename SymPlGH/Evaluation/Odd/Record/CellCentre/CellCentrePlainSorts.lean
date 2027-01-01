module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainZero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.CarriedCancelJ
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLegForm
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The plain first marginal of the centre on the first shore at the codes of the cell (Lemma 15.17)

Lemma 15.17 (the comparison reader as the passed partition of the actions of its points),
Lemma 15.17 (the turned action of the centre on the head letter).

At the codes of the cell with the comparison codes on the cut range read on sub-codes (`sortsLeftD` of `cellSorts`
for a choice `J` of the laws of the code on the cut range whose end cut is read from the fine cut of the cell), the
slices of the host action of the centre on the first shore (the turned action
`centreHeadAct` read through the isometry of the code of the centre) are the plain marginal `Σ_h λ conj(M(z, h))` of
the slices of the action of the comparison code by the scaled legs of the chart of the host letters
(`centre_plain_sorts`), `M = cellJZCutPushD` and `λ = b_J / b_Z`. The slices of the host action are
`(Σ_w E_Z(w, z) A_w) ⊗ 1` (`placeSlice_centreHostAction`); those of the comparison code are the passed partition of the
actions of its points in the middle through its first half-passage (`openedPointAction_slice_passed`); on the first
shore the action of the legs is the action with the pin moved (`cellLegsAct_zero_eq`, `middleAction_sorts_zero`); the
identity of the two is `centre_plain_zero`, with the square of the marginal (`marginal_codeBlock`) and the image of the
position map in the sub-code (`jCutDiag_image`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock)
open scoped Kronecker

/-- **Passed sums with equal middles and passages are equal**: `Σ_k M_k (T_(k y) ⊗ 1) = Σ_k M'_k (T'_(k y) ⊗ 1)`. -/
theorem sum_passed_congr {ι Yq Z : Type} [Fintype ι] [Fintype Yq] [DecidableEq Yq] [Fintype Z] [DecidableEq Z]
    (M M' : ι → Matrix (Yq × Z) (Yq × Z) ℂ) (T T' : Matrix (Yq × ι) (ι × Yq) ℂ) (y : ι) (hM : ∀ k, M k = M' k)
    (hT : T = T') :
    ∑ k, M k * (codeBlock T k y ⊗ₖ (1 : Matrix Z Z ℂ)) = ∑ k, M' k * (codeBlock T' k y ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  subst hT
  exact Finset.sum_congr rfl fun k _ => by rw [hM k]

/-- **The first half-passage at the first shore is the half-passage through the left carrier of the grade of
`Wᵛ`.** -/
theorem keptSel_first_zero {period : ℕ} [NeZero period] {α : Type} (V W : Charged.KeptGrade period → α) :
    Charged.keptSel period V W (Charged.chargeOf period (Charged.dletter period (decide ((0 : Fin 2) = 1))
      (ExpansionTable.pairDeg period (decide ((0 : Fin 2) = 1))))) (Charged.isKeptD_pairDeg period _) =
      W (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period false Degree.negOne))
        (Charged.isKeptD_pairDeg period false)) := by
  have h0 : (Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).1 =
      false := by
    rw [Charged.chargeOf_dletter, Charged.letterEquiv_letter]
  unfold Charged.keptSel
  exact ite_eq_right_of_eq_false _ _ (eq_false (Bool.ne_true_of_eq_false h0))

namespace RNatCell

set_option quotPrecheck false

open scoped Notation.LObjY Notation.XW Notation.JL_scL_etc Notation.cSY Notation.MDL

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (J : Y.JCutCompData) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y ((scL) (.comp j)).K ((scL) (.comp j)).Pw (kc j))

/-- **The middle actions of the comparison code on the first shore are those of the legs with the pin moved**, scaled
by `jScale n · c_S⁻²`. -/
theorem middleAction_sorts_zero
    (hw : ∀ j, ((DtL) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (hc : c = (Y.jScale (JL).n * ((cSY) ^ 2)⁻¹)) (k : ((DtL) (RNatSort.comp 0)).code.H) :
    middleAction ((DtL) (RNatSort.comp 0)).emb ((fun j x => c • Y.cellLegsAct (DtL) Y.jHostChartW hw j x) 0) k =
      ∑ w, ((DtL) (RNatSort.comp 0)).emb w k • ((Y.jScale (JL).n * ((cSY) ^ 2)⁻¹) •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) w)) :=
  Finset.sum_congr rfl fun w _ => by
    beta_reduce
    rw [cellLegsAct_zero_eq Y (DtL) hw w, hc]

/-- **The plain first marginal of the centre on the first shore at the codes of the cell**
(Lemma 15.17): the slice at `z` of the host action of the centre is `Σ_h λ conj(M(z, h))` times the slice at `h` of
the action of the comparison code by the legs of the chart of the host letters, `λ = b_J / b_Z`. -/
theorem centre_plain_sorts (L : CrossLaws (DtL)) (hk : kc 0 = (KJL).code.P.rank)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
      Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
      Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.jFineCut J.Dm Dw Dc)
    (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : ∀ j, ((DtL) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (hc : c = (Y.jScale (JL).n * ((cSY) ^ 2)⁻¹)) (z : (zWordCode Y).codeR.H) :
    placeSlice (ResolvedChargedData.centreHostAction (DtL) L
        (centreHeadAct (Dt := DtL) rfl (centreKappa Y) (zWordCode Y).eOf) 0) (kterm% z) =
      ∑ h : Fin (kc 0), ((KJL).b / (zWordCode Y).b * star ((MDL) z h)) •
        placeSlice (openedPointAction (DtL) L (fun j x => c • Y.cellLegsAct (DtL) Y.jHostChartW hw j x) 0)
          (kterm% h) := by
  have hvF := Y.jCutDiag_image (JL).Dm (JL).n (JL).h (JL).hs (JL).hE (k := kc 0) (kterm% (Dd 0)) hk
  have hsq := fun hJ z' => Y.marginal_codeBlock (JL).Dm (JL).n (JL).h (JL).hs (JL).hE (k := kc 0)
    (kterm% (Dd 0)) ((KJL).b / (zWordCode Y).b) kgW hJ z'
  have e := Y.centre_plain_zero hper (JL).Dm (JL).n (JL).h (JL).hs (JL).hE (k := kc 0) (kterm% (Dd 0)) hvF
    hr hm (kterm% (hw 0)) _ hsq z
  have l := ResolvedChargedData.placeSlice_centreHostAction (DtL) L
    (centreHeadAct (Dt := DtL) rfl (centreKappa Y) (zWordCode Y).eOf) 0 (kterm% z)
  have m0 := Y.middleAction_sorts_zero hper Hg Hz J kc Dd hw c hc
  have r := fun y : Fin (kc 0) => (openedPointAction_slice_passed (DtL) L
    (fun j x => c • Y.cellLegsAct (DtL) Y.jHostChartW hw j x) 0 (kterm% y)).trans
      (sum_passed_congr _ _ _ _ _ m0 (keptSel_first_zero _ _))
  refine l.trans (Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun y _ => ?_)))
  · kernel_refl
  · exact congrArg (_ • ·) (by kernel_exact (r y).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
