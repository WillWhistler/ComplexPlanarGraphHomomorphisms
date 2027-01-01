module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRuleOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the host of the cell at new codes with the relations of their relative units (Section 15)

Lemmas 13.19, 13.25, 13.27, 15.16, 15.17 and 17.24.

* `exists_cellWireLetter_of_wireLetter`: the wire letters of the bent datum are the letters of the wire of the cell;
* `cellPinRule_of_copyRule_rel`: **at new codes whose relative units satisfy `RelLeft`, `RelMix` and `RelCross`, the
  rule of the copies of the single-lift cable gives its rule** (`CellPinRule`);
* `cellWireCellUnit_projRule_of_rel`: **the projection rule for the host of the cell with the unit incidence** at such
  new codes, with `RelMixOpened` and isometric embeddings (`cellWireCell_projRule`);
* `cellWireCellUnit_projRule_sorts`: the rule at the codes of the cell at the sorts (`sortsLeft`).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


section General

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : N.Placement) {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2
  Notation.WAY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY
  Notation.cw_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.VacY
  Notation.BraidedY Notation.cwe_cwd Notation.Rb_2 Notation.lawsb_2 Notation.PcY Notation.WFPB_2 Notation.TAY_2

set_option hygiene false in
local notation "JY" => (Σ t, Cd.X (Sum.inr t))

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

include Np in
/-- **The wire letters of the bent datum are the letters of the wire of the cell**: `wire` is the letter `false`,
`wireDual` the letter `true`. -/
theorem exists_cellWireLetter_of_wireLetter (c : Fin (Rn).letters) (hc : X.WireLetter R' (Eb) c) :
    ∃ b, c = cw b := by
  rcases hc with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}

open scoped Notation.hWY_3

end Rule

end General


section Sorts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y)
  (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (Np : (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).Placement)
  {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).G
    (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.NY Notation.Eb Notation.Rn_RLaws Notation.Cfc_cw_etc Notation.YB Notation.RngY Notation.ExtCY_2
  Notation.WAY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_3 Notation.VacY Notation.BraidedY
  Notation.Rb_4 Notation.lawsb_5 Notation.PcY

section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}

open scoped Notation.WFPB_2 Notation.hWY_4

end Rule

end Sorts

end RNatCell

end SymPlGH.Evaluation.Odd.Record
