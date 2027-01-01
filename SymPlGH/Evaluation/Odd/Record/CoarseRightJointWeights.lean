module

public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsPositions
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePlaceCutBlocks
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Evaluation.Odd.Record.CompositeFrameInputs
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostBridges
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.FrobPairMate
public import SymPlGH.Evaluation.Odd.Record.HeadProjectionsOuter
public import SymPlGH.Evaluation.Odd.Record.HeadPieceRightMet
public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The old right met traces from the right head weights and their refinement by the centre selector
(Lemma 15.17, the opposite and the right trace)

Lemma 15.17 (the right trace of a composite piece is the counit at `d_B` on the blocks it
meets), Lemma 15.17 (the readers natural for the code passages), Lemma 15.17.

* `RNatCell.coarseRight_of_joint_weights`: from idempotent right head weights `W^R` (`hWR`), the carried joint traces
  `tr(C^L C^R C_h) = d_B W^R(p_L, p_R, h)` (`hjC`), the copy codes of the heads and the natural readers, the carried
  partial trace of an old piece `D_3 = cut · Θ_i` is `d_B` times a block mask, so on every block it meets the carried
  met trace is `d_B tr E_α`.
* `RNatCell.right_met_of_passed_selector`: a refined piece `M` with `P M = M`, `M² = M` and
  `B c M = g B c P` has the old met trace on every block it meets (there `g = 1`).
* `RNatCell.right_selector_from_blocks`: the projected passage `c M = (1 ⊗ G) c P` with `E_α G = g_α E_α` gives
  `B c M = g_α B c P` for `B = 1 ⊗ E_α`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {Y : Type} [Fintype Y] [DecidableEq Y]
private theorem joint_projection₃ {A B T : Matrix Y Y ℂ} (hA : IsOrthProjection A) (hB : IsOrthProjection B)
    (hT : IsOrthProjection T) (hAB : A * B = B * A) (hAT : A * T = T * A) (hBT : B * T = T * B) :
    IsOrthProjection (A * B * T) := by
  have hABT : (A * B) * T = T * (A * B) := by
    rw [Matrix.mul_assoc, hBT, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · calc A * B * T * (A * B * T) = (A * B) * (A * B) * (T * T) := by
          rw [Matrix.mul_assoc (A * B) T, ← Matrix.mul_assoc T, ← hABT]
          simp only [Matrix.mul_assoc]
      _ = A * B * T := by
          rw [Matrix.mul_assoc A B (A * B), ← Matrix.mul_assoc B A B, ← hAB, Matrix.mul_assoc A B B,
            ← Matrix.mul_assoc A A, hA.idempotent, hB.idempotent, hT.idempotent]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.hermitian, hB.hermitian, hT.hermitian, ← hAB, ← hABT]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.EX Notation.HA Notation.ZA

set_option hygiene false in
local notation "PassN" j:max => (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.WY SymPlGH.Evaluation.Odd.Record.Notation.KJ

/-- The old right met traces from the right head weights. -/
theorem coarseRight_of_joint_weights (Y : RNatCell S C finite)
    {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
    (R' : Cd.FrameResolution k)
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word =
      Y.keptWord ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord))) (c : ℂ)
    (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hnatJ : ∀ j t, PassReaderNatural ((PassN j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j))) (placeSlice (J.ρ j)))
    (WR : ∀ j : Fin 2, ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
      ((openedNewCodes Dt L).family.code (Sum.inl true)).H × (KJ j).H → ℂ)
    (hWR : ∀ a pL pR g, ∑ h, ∑ h₂, (KJ a).m g (h, h₂) * WR a (pL, pR, h) * WR a (pL, pR, h₂) = WR a (pL, pR, g))
    (hjC : ∀ (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
      (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) (h : (KJ j).H),
      (carriedFibre ((PassN j).pass (Sum.inl false)) (fun g => (placeSlice (HA false j) g)ᴴ) pL *
        carriedFibre ((PassN j).pass (Sum.inl true)) (fun g => (placeSlice (HA true j) g)ᴴ) pR *
        carriedFibre ((PassN j).pass (Sum.inr (RNatSort.comp j))) (fun g => (placeSlice (J.ρ j) g)ᴴ) h).trace =
        (Y.hostDB : ℂ) * WR j (pL, pR, h))
    (hc_l : ((openedNewCodes Dt L).family.code (Sum.inl false)).IsCopy)
    (hcR : ((openedNewCodes Dt L).family.code (Sum.inl true)).IsCopy)
    (hd0 : (Y.hostDB : ℂ) ≠ 0)
    (a : Fin 2) (i : Fin ((EX).rs a).n) (u : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
    (α : Fin X.refUnits.blocks)
    (hne : ((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α) * (X.pairPassB a *
        ((X.placeCut (W := WY a) (Sum.inl false) (HA false a) u.1 *
          X.placeCut (W := WY a) (Sum.inl true) (HA true a) u.2) *
          X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) * (X.pairPassB a)ᴴ) ≠ 0) :
    (((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α) * (X.pairPassB a *
        ((X.placeCut (W := WY a) (Sum.inl false) (HA false a) u.1 *
          X.placeCut (W := WY a) (Sum.inl true) (HA true a) u.2) *
          X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) * (X.pairPassB a)ᴴ)).trace =
      (Y.hostDB : ℂ) * (X.blockE α).trace := by
  have hp : X.pairPassB a = R'.carrierPass (PassN a) :=
    ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a
  have htr := hjC a
  have hcomm := carriedSuppW₃_comm_leftMulM R' (s₁ := Sum.inl false) (s₂ := Sum.inl true)
    (s₃ := Sum.inr (RNatSort.comp a))
    (HA false a) (HA true a)
    (J.ρ a) (PassN a)
    (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap (Fin q))
    ((openedNewCodes Dt L).frobPairCarrier_mateOf C finite a)
    (headAction_placeAction (copiedPt S) false a) (headAction_placeAction (copiedPt S) true a) (J.hρ a)
    (headAction_natural (copiedPt S) (copiedPt_flips Y.M) hflip false a)
    (headAction_natural (copiedPt S) (copiedPt_flips Y.M) hflip true a) (hnatJ a)
    (WR a) u.1 u.2 i (Y.hostDB : ℂ) hd0 htr
  obtain ⟨pr, h01, hmask⟩ := X.carriedSuppW₃_blockMask_of_comm (s₁ := Sum.inl false) (s₂ := Sum.inl true)
    (s₃ := Sum.inr (RNatSort.comp a)) (WR a) u.1 u.2 i
    (headProjL_orth R' hc_l hcR u.1 u.2 (fun p q => (openedNewCodes Dt L).headCross_leftMulM R' u.1 u.2 p q))
    (headProjL_sum R' hc_l hcR u.1 u.2) (hWR a) hcomm
  have hval : (((1 : Matrix (WY a) (WY a) ℂ) ⊗ₖ X.blockE α) * (X.pairPassB a *
        ((X.placeCut (W := WY a) (Sum.inl false) (HA false a) u.1 *
          X.placeCut (W := WY a) (Sum.inl true) (HA true a) u.2) *
          X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) * (X.pairPassB a)ᴴ)).trace =
      (Y.hostDB : ℂ) * (pr α * (X.blockE α).trace) := by
    rw [Matrix.trace_mul_comm, hp]
    refine (trace_carried_openedReaders₃_jw R' (s₁ := Sum.inl false) (s₂ := Sum.inl true)
      (s₃ := Sum.inr (RNatSort.comp a)) (HA false a) (HA true a) (J.ρ a) (PassN a)
      (headAction_placeAction (copiedPt S) false a) (headAction_placeAction (copiedPt S) true a) (J.hρ a)
      (headAction_natural (copiedPt S) (copiedPt_flips Y.M) hflip false a)
      (headAction_natural (copiedPt S) (copiedPt_flips Y.M) hflip true a) (hnatJ a)
      (WR a) u.1 u.2 i (X.blockE α) (Y.hostDB : ℂ) htr).trans ?_
    rw [hmask]
    exact congrArg _ (X.trace_blockSum_mul_blockE pr α)
  have hproj : IsOrthProjection ((X.placeCut (W := WY a) (Sum.inl false) (HA false a) u.1 *
      X.placeCut (W := WY a) (Sum.inl true) (HA true a) u.2) *
      X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) := by
    refine joint_projection₃ ⟨?_, X.placeCut_herm (headAction_placeAction (copiedPt S) false a) u.1⟩
      ⟨?_, X.placeCut_herm (headAction_placeAction (copiedPt S) true a) u.2⟩ ⟨?_, (EX).herm a i⟩
      (Y.splitHeads_cross L R' X hflip a u.1 u.2) (Y.splitHeads_commL L R' X J hmem hright hflip hw c hρ hV a u.1 i)
      (Y.splitHeads_commR L R' X J hmem hright hflip hw c hρ hV a u.2 i)
    · have e := X.placeCut_orth (headAction_placeAction (copiedPt S) false a) u.1 u.1
      rwa [ite_eq_left rfl] at e
    · have e := X.placeCut_orth (headAction_placeAction (copiedPt S) true a) u.2 u.2
      rwa [ite_eq_left rfl] at e
    · have e := (EX).orth a i i
      rwa [ite_eq_left rfl] at e
  rcases h01 α with h0 | h1
  · exfalso
    refine hne (blockCut_eq_zero_of_trace _ ?_ ?_ _ hproj.hermitian hproj.idempotent _ ?_)
    · rw [conjTranspose_kronecker, conjTranspose_one, X.blockE_herm]
    · rw [← mul_kronecker_mul, Matrix.one_mul, X.blockE_mul, ite_eq_left rfl]
    · exact hval.trans (by rw [h0, zero_mul, mul_zero])
  · exact hval.trans (by rw [h1, one_mul])

/-- A right met trace from a passed selector. -/
theorem right_met_of_passed_selector {I W : Type} [Fintype I] [Fintype W]
    (P M : Matrix I I ℂ) (c : Matrix W I ℂ) (B : Matrix W W ℂ) (a d : ℂ)
    (hp : P * M = M) (hm : M * M = M)
    (hs : B * (c * M) = a • (B * (c * P)))
    (hold : B * (c * P * cᴴ) ≠ 0 → (B * (c * P * cᴴ)).trace = d)
    (hne : B * (c * M * cᴴ) ≠ 0) : (B * (c * M * cᴴ)).trace = d := by
  have hz : B * (c * M) ≠ 0 := by
    intro e
    apply hne
    rw [← Matrix.mul_assoc, e, Matrix.zero_mul]
  have e := congrArg (fun A => A * M) hs
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc c M, hm,
    Matrix.mul_assoc B (c * P), Matrix.mul_assoc c P, hp] at e
  have ha : a = 1 := by
    have h : (a - 1) • (B * (c * M)) = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hz)
  rw [ha, one_smul] at hs
  rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc] at hne ⊢
  exact hold hne

/-- A right selector from blocks. -/
theorem right_selector_from_blocks {K W : Type} [Fintype K] [Fintype W] [DecidableEq W]
    (E G : Matrix K K ℂ) (a : ℂ) (hg : E * G = a • E)
    (c : Matrix (W × K) (K × W) ℂ) (M P : Matrix (K × W) (K × W) ℂ)
    (hs : c * M = ((1 : Matrix W W ℂ) ⊗ₖ G) * (c * P)) :
    ((1 : Matrix W W ℂ) ⊗ₖ E) * (c * M) = a • (((1 : Matrix W W ℂ) ⊗ₖ E) * (c * P)) := by
  rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hg, Matrix.kronecker_smul, Matrix.smul_mul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
