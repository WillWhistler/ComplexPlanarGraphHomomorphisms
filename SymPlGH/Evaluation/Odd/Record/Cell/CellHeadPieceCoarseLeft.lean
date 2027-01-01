module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPieceTracesIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The coarse traces of the head pieces at the cell from the left weights alone (Lemma 15.17)

See Lemmas 15.17 and 13.19.

The coarse traces of a head piece on the left, `tr((E_α ⊗ 1) Π) = c tr E_α` at every block `E_α` the piece meets, are
read on the left of the incidence only: they come from the joint slices `ρ_J(h) B^R_(p') B^L_p` with traces
`c conj W^L`, the idempotence of the head columns of `W^L` in the Frobenius product of the comparison code, and the
left supports `E_(W^L)` commuting with the right multiplications, which makes each of them a `0/1` block mask
(`RNatCell.cellHeadPiece_masksL_idem`, `RNatCell.cellHeadPiece_coarseL_idem`). No right weight and no carried trace
enters: the right head weights are read at the surviving centre index (Lemma 15.17) and are
not needed for the coarse traces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ComplexRecordData (carriedFibre)
open scoped Kronecker

private theorem sum_smul_kronecker_oneL {ι G W : Type} [Fintype ι] [DecidableEq W] (c : ι → ℂ)
    (E : ι → Matrix G G ℂ) :
    (∑ α, c α • (E α ⊗ₖ (1 : Matrix W W ℂ))) = (∑ α, c α • E α) ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨i, w⟩ ⟨j, v⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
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
  (hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := Dt) (L := L) R' (copiedPt S),
    z ∈ X.L.complexEmbedding.range)
  {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
  (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ)
  (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x))
  (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
  (h₁ : cellWireWords Y H) (hl : (cellLegL Y χ).hom ∈ (EActY).actual)
  (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
  (hr : (cellLegR Y χ).hom ∈ (EActY).actual)
  (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))


include hflip hfield hρ hχ hzχ h₁ hl hz hr hV in
/-- **The block masks of the coarse traces of the head pieces from the left weights** (Lemma 15.17): with
COPY old codes crossing literally at the head slots, joint slices of traces `c conj W^L`, head columns of `W^L`
idempotent in the Frobenius product and left supports `E_(W^L)` commuting with the right multiplications, every head
piece of the scaled legs has the left traces `c tr(Σ p_β E_β · Σ c_β E_β)` of one `0/1` block mask `p`. -/
theorem cellHeadPiece_masksL_idem (cw : ℂ) (hcw : star cw = cw)
    (WL : ∀ j : Fin 2, ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
      ((openedNewCodes Dt L).family.code (Sum.inl true)).H ×
      ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H → ℂ)
    (hc_l : ((openedNewCodes Dt L).family.code (Sum.inl false)).IsCopy)
    (hcR : ((openedNewCodes Dt L).family.code (Sum.inl true)).IsCopy)
    (hxR : ∀ (iL : Fin (Fintype.card (Cd.X (Sum.inl false)))) (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) p q,
      rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR q) *
          rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL p) =
        rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL p) *
          rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR q))
    (hWL : ∀ a pL pR j, ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).m j (h, h₂) *
      WL a (pL, pR, h) * WL a (pL, pR, h₂) = WL a (pL, pR, j))
    (hcommL : ∀ (a : Fin 2) (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
      (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
      (w : Fin k → ℂ), openedSuppW₃ R' (WL a) iL iR i * rightMulM R'.toSlotFrame.mul w =
        rightMulM R'.toSlotFrame.mul w * openedSuppW₃ R' (WL a) iL iR i)
    (hjS : ∀ (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
      (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H)
      (h : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H),
      (placeSlice (J.ρ j) h * placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) pL).trace =
      cw * star (WL j (pL, pR, h))) :
    ∀ (a : Fin 2)
      (p : Fin ((X.extendedReadersOfOpened J hmem hright).rs a).n ×
        (Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).Cut a),
      ∃ pl : Fin X.refUnits.blocks → ℂ, (∀ β, pl β = 0 ∨ pl β = 1) ∧
        ∀ cα : Fin X.refUnits.blocks → ℂ,
          ((∑ β, cα β • (X.blockE β ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
              (WordIdx X.base.letterDim (X.pairOf a)) ℂ))) *
            ((Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).cut a p.2 *
              X.legPairReader (X.extendedReadersOfOpened J hmem hright).srt
                (X.extendedReadersOfOpened J hmem hright).rs (X.extendedReadersOfOpened J hmem hright).img
                (X.extendedReadersOfOpened J hmem hright).act a p.1)).trace =
            cw * ((∑ β, pl β • X.blockE β) * ∑ β, cα β • X.blockE β).trace := by
  intro a p
  obtain ⟨pl, h0l, hZr⟩ := X.openedSuppW₃_blockMask_of_comm (WL a) p.2.1 p.2.2 p.1
    (headProjR_orth R' hc_l hcR p.2.1 p.2.2 (hxR p.2.1 p.2.2)) (headProjR_sum R' hc_l hcR p.2.1 p.2.2) (hWL a)
    (hcommL a p.2.1 p.2.2 p.1)
  refine ⟨pl, h0l, fun cα => ?_⟩
  rw [sum_smul_kronecker_oneL cα X.blockE]
  refine (trace_kron_mul_openedReaders₃_jw (s₃ := Sum.inr (RNatSort.comp a)) R'
    (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false a)
    (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true a) (J.ρ a) (WL a) p.2.1 p.2.2 p.1
    (∑ α, cα α • X.blockE α) cw hcw (fun pL pR h => hjS a pL pR h)).trans ?_
  rw [hZr, Matrix.trace_mul_comm]
  try rfl

include hflip hfield hρ hχ hzχ h₁ hl hz hr hV in
/-- **The coarse traces of the head pieces at a block from the left weights** (Lemma 15.17): a head piece of
the scaled legs meeting `E_α ⊗ 1` has the trace `c tr E_α` there, from the joint slice traces `c conj W^L`, the
idempotent head columns of `W^L` and the left supports commuting with the right multiplications. -/
theorem cellHeadPiece_coarseL_idem (cw : ℂ) (hcw : star cw = cw)
    (WL : ∀ j : Fin 2, ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
      ((openedNewCodes Dt L).family.code (Sum.inl true)).H ×
      ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H → ℂ)
    (hc_l : ((openedNewCodes Dt L).family.code (Sum.inl false)).IsCopy)
    (hcR : ((openedNewCodes Dt L).family.code (Sum.inl true)).IsCopy)
    (hxR : ∀ (iL : Fin (Fintype.card (Cd.X (Sum.inl false)))) (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) p q,
      rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR q) *
          rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL p) =
        rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL p) *
          rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR q))
    (hWL : ∀ a pL pR j, ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp a))).m j (h, h₂) *
      WL a (pL, pR, h) * WL a (pL, pR, h₂) = WL a (pL, pR, j))
    (hcommL : ∀ (a : Fin 2) (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
      (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp a)))))
      (w : Fin k → ℂ), openedSuppW₃ R' (WL a) iL iR i * rightMulM R'.toSlotFrame.mul w =
        rightMulM R'.toSlotFrame.mul w * openedSuppW₃ R' (WL a) iL iR i)
    (hjS : ∀ (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
      (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H)
      (h : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H),
      (placeSlice (J.ρ j) h * placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) pL).trace =
      cw * star (WL j (pL, pR, h))) :
    ∀ (a : Fin 2)
      (p : Fin ((X.extendedReadersOfOpened J hmem hright).rs a).n ×
        (Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).Cut a)
      (α : Fin X.refUnits.blocks),
      (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          ((Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).cut a p.2 *
            X.legPairReader (X.extendedReadersOfOpened J hmem hright).srt
              (X.extendedReadersOfOpened J hmem hright).rs (X.extendedReadersOfOpened J hmem hright).img
              (X.extendedReadersOfOpened J hmem hright).act a p.1) ≠ 0 →
        ((X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
            (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          ((Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).cut a p.2 *
            X.legPairReader (X.extendedReadersOfOpened J hmem hright).srt
              (X.extendedReadersOfOpened J hmem hright).rs (X.extendedReadersOfOpened J hmem hright).img
              (X.extendedReadersOfOpened J hmem hright).act a p.1)).trace =
          cw * (X.blockE α).trace := by
  have e := ResolvedChargedData.ExtendedReaders.HeadCuts.hcoarseL_of_masks_scale
    (Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV) cw
    (Y.cellHeadPiece_masksL_idem L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV cw hcw WL
      hc_l hcR hxR hWL hcommL hjS)
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
