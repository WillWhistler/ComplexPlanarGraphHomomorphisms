module

public import SymPlGH.Evaluation.Odd.Record.LegsSecondComparison
public import SymPlGH.Evaluation.Odd.Record.ForwardSquaresOfPush
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainSecondSorts
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The second-leg comparison at the cut codes

The second-leg comparison at the cut codes (Lemma 15.17): at the comparison codes on the cut range read on
diagonal sub-codes of full rank, with the end-cut readings and maps, the scaled action by the legs of the chart of the
host letters compares on the second leg at both shores (`legsSecondComparison_of_cut`), from `centre_plain_second`
through the first passage of the pair, the passing squares of the scaled push (`forward_squares_of_push`) and the
change of shore along the pair unitary (`second_slices`).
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

open SymPlGH.Evaluation.Odd SymPlGH.Even.Record
set_option maxHeartbeats 1000000 in
/-- The slices of the opened point action of the comparison code at a copy are the passed partition of its middle
action, conjugated by the pair unitary on the second copy. -/
theorem second_slices {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (G : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (A : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (B : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (h₀ : A 0 = B 0) (h₁ : ∀ x, A 1 x = (pairOneSrc (period := period) D)ᴴ * B 1 x * pairOneSrc (period := period) D)
    (b : Fin 2) (c : (Dt (RNatSort.comp b)).code.H) :
    let p₀ := refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inr (RNatSort.comp b))) id (middleAction (Dt (RNatSort.comp b)).emb (B b)) c
    placeSlice (openedPointAction Dt L A b) c =
      if b = 0 then p₀ else (pairOneSrc (period := period) D)ᴴ * p₀ * pairOneSrc (period := period) D := by
  fin_cases b
  · dsimp only
    erw [ite_eq_left (by decide), ← h₀]
    exact CodeOpening.pointAction_slice (openedCodeOpening Dt L (RNatSort.comp 0)) 0 (A 0) c
  · dsimp only
    rw [ite_eq_right (by decide)]
    exact pointSlice_one L G hV A (B 1) h₁ c

/-- The second-leg identity for the passages `Sz'` and `Sj'` also holds for equal passages `Sz` and
    `Sj`. -/
theorem second_rewrite {Y W J Z : Type} [Fintype J] [Fintype Z] [Fintype Y] [Fintype W] [DecidableEq W]
    {Sz Sz' : Matrix (Y × Z) (Z × Y) ℂ} {Sj Sj' : Matrix (Y × J) (J × Y) ℂ}
    (hz : Sz = Sz') (hj : Sj = Sj')
    (B : J → Matrix (Y × W) (Y × W) ℂ) (M : Z → Matrix W W ℂ) (F : Matrix J Z ℂ) (m : Z)
    (h : (∑ z, passageBlock Sz' z m ⊗ₖ M z) = ∑ c, F c m • refPassedPartition Sj' id B c) :
    (∑ z, passageBlock Sz z m ⊗ₖ M z) = ∑ c, F c m • refPassedPartition Sj id B c := by
  rw [hz, hj, h]

namespace RNatCell

set_option quotPrecheck false

open scoped Notation.LObjY Notation.XW Notation.JL_scL_etc Notation.cSY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (J : Y.JCutCompData) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y ((scL) (.comp j)).K ((scL) (.comp j)).Pw (kc j))

set_option maxHeartbeats 3000000 in
/-- At the cut codes read on diagonal sub-codes of full rank, with the end-cut readings and maps, the scaled action by
the legs of the chart of the host letters satisfies the second-leg comparison (Lemma 15.17). -/
theorem legsSecondComparison_of_cut (L : CrossLaws (DtL)) (hk : ∀ b, kc b = (KJL).code.P.rank)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
      Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
      Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.jFineCut J.Dm Dw Dc)
    (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : ∀ j, ((DtL) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (hc : c = (Y.jScale (JL).n * ((cSY) ^ 2)⁻¹))
    (hV : ∀ t m, ((DtL) t).passV m = restrictProbePassage (srcMat D m) (((DtL) t).passW m)) :
    Y.LegsSecondComparison L (openedPointAction (DtL) L (fun j x => c • Y.cellLegsAct (DtL) Y.jHostChartW hw j x)) := by
  intro hZ b
  subst c
  let A := fun (j : Fin 2) x => (Y.jScale J.n * ((cSY) ^ 2)⁻¹) • Y.cellLegsAct (DtL) Y.jHostChartW hw j x
  let B := fun (j : Fin 2) (x : openedIdx S ((DtL) (RNatSort.comp j)).word) =>
    (Y.jScale J.n * ((cSY) ^ 2)⁻¹) • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (cast (congrArg (openedIdx S) (hw j)) x)
  have h₁ : ∀ x, A 1 x = (pairOneSrc (period := period) D)ᴴ * B 1 x * pairOneSrc (period := period) D := by
    intro x
    unfold B
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  let M : Matrix ((DtL) RNatSort.centre).code.H ((DtL) (RNatSort.comp b)).code.H ℂ :=
    kterm% (Y.cellJZCutPushRD J.Dm J.n J.h J.hs J.hE (k := kc b) (kterm% (Dd b)))
  have hV' : ∀ m, MatrixPassNatural (((DtL) (RNatSort.comp b)).passV m) (((DtL) RNatSort.centre).passV m) M :=
    fun m => by
      kernel_exact Y.cellJZCutPushRD_openedV J.Dm J.n J.h J.hs J.hE (k := kc b) (kterm% (Dd b))
        hper Hz (kterm% ((scL) (.comp b)).Hd) m
  have hW' : ∀ m, MatrixPassNatural (((DtL) (RNatSort.comp b)).passW m) (((DtL) RNatSort.centre).passW m) M :=
    fun m => by
      kernel_exact Y.cellJZCutPushRD_openedW J.Dm J.n J.h J.hs J.hE (k := kc b) (kterm% (Dd b))
        hper Hz (kterm% ((scL) (.comp b)).Hd) m
  have hO : ∀ o, MatrixPassNatural
      (oldMix S ((DtL) (RNatSort.comp b)).code ((DtL) (RNatSort.comp b)).word ((DtL) (RNatSort.comp b)).emb o)ᴴ
      (oldMix S ((DtL) RNatSort.centre).code ((DtL) RNatSort.centre).word ((DtL) RNatSort.centre).emb o)ᴴ M :=
    fun o => by
      kernel_exact Y.cellJZCutPushRD_hO J.Dm J.n J.h J.hs J.hE (k := kc b) (kterm% (Dd b)) hper Hz
        (kterm% ((scL) (.comp b)).Hd) o
  have hf := forward_squares_of_push (DtL) L (s := RNatSort.comp b) (t := RNatSort.centre)
    M ((KJL).b / (zWordCode Y).b) hV' hW' hO
  let N := openedNewCodes (DtL) L
  let p₀ := refPassedPartition ((pairFirstCarrier period N.V' N.W' 0).pass (Sum.inr (RNatSort.comp b))) id
    (middleAction ((DtL) (RNatSort.comp b)).emb (B b))
  refine ⟨((KJL).b / (zWordCode Y).b) • Mᴴ, p₀, hf.1, hf.2, ?_, ?_⟩
  · intro z
    have he := Y.centre_plain_second J.Dm J.n J.h J.hs J.hE (k := kc b) (kterm% (Dd b)) (hk b) hr hm
      (kterm% (hw b)) (kgW) (kterm% z)
    have hp (t : RNatSort) : (pairFirstCarrier period N.V' N.W' 0).pass (Sum.inr t) = ((DtL) t).passW (kgW) :=
      (openedNewCodes_pairFirst_pass (DtL) L 0 t).trans (keptSel_first_zero _ _)
    kernel_exact second_rewrite (hp RNatSort.centre) (hp (RNatSort.comp b))
      (middleAction ((DtL) (RNatSort.comp b)).emb (B b))
      (fun w => Y.secondLegAtCentre (kterm% w)) (((KJL).b / (zWordCode Y).b) • Mᴴ) z (kterm% he)
  · intro y
    kernel_exact second_slices (DtL) L Y.M hV A B rfl h₁ b y

end RNatCell
end SymPlGH.Evaluation.Odd.Record
