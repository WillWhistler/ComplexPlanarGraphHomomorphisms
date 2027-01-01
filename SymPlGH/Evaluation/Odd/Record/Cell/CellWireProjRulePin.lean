module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRuleSorts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the host of the cell from the rule of the single-lift cable (Section 15)

Lemmas 15.16 and 15.17.

`cellWireCellUnit_projRule_of_pinRule`: **the projection rule for the host of the cell with the unit incidence** at new
codes with `RelMixOpened` and isometric embeddings, from the rule of the single-lift cable (`CellPinRule`) in place of
the rule of its copies with the pair relations (`cellWireCellUnit_projRule_of_rel`). At the codes with the comparison
codes on their pin-summed sub-codes the pairs are adjoined only at the bundle sorts (Section 15), so the rule of the
single-lift cable is the input there.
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

section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}

open scoped Notation.hWY_3

/-- **The projection rule for the host of the cell with the unit incidence from the rule of the single-lift cable**
(Lemmas 15.16 and 15.17): for new codes with isometric embeddings satisfying
`RelMixOpened`, a code `K` of the cell on the word of the host detector with passages `Pp` through the letters that
are the passages of the host detector, the vacua of the realized host with the passages `cellWirePass₀`, the crossing
`cellWireCross₀` and the unit incidence satisfy the projection rule on the wire letters for the bimodule maps
realized at the member frame placement of the bend datum, given the right-linearity of the realized identity of the
strand word of the lift `true` and of its record cables, the presentation identity at the single-lift cables and the
rule of the single-lift cable itself (`CellPinRule`). -/
theorem cellWireCellUnit_projRule_of_pinRule (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)
    {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
      Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
    (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)
    (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
    (UL : Matrix (Fin q) (Fin q) X.L.K) (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y Pp b))
    (hper₁ : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
    (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
    (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
    (hNe : CellNatural Y N R' X (Eb) e) (hNm : CellNatural Y N R' X (Eb) mu)
    (hNu : CellNatural Y N R' X (Eb) u)
    (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
    (c₀ : ι → (Rb).OMap [] (hWY)) (s₀ : ι → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K)
    (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X (Eb) hK hO K)
      (cellHostMul Y N R' X (Eb) hK hO K) (cellHostUnit Y N R' X (Eb) hK hO K)
      (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL) dB (c₀ i) (s₀ i))
    (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i)
      (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i)) =
        RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i))
    (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
    (hstabm : ∀ k, O.act k O.base = O.base →
      RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X (Eb) hK hO K) = cellHostMul Y N R' X (Eb) hK hO K)
    (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
    (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X (Eb) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X (Eb) hK hO true l))
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hC2 : ∀ x, CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hrule : ∀ x l, CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l) :
    (cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A (cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL)
      (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL) c₀ s₀ Unit (Rb).unitIncZ dB root (Rb).unitSlotInc ⊤
      (obimod_cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL hN hper₁ h₁ h₂ hUL)
      (obimod_cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL hN hper₁ h₁ h₂ hUL hNe) hcd hQs
      (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
      (RecordDatum.unitIncZ_letter (lawsb)) root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
      (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)).vacua.ProjRuleOn (X.WireLetter R' (Eb))
      (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J) :=
  cellWireCell_projRule Y N R' Np xfer roots conj keep X E hK hO K Pp hP hNe hNm hNu O A
    (cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL)
    (fun b => cellWirePass₀_cellWireLetter Y N R' X (Eb) hK hO K Pp UL b)
    (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL) c₀ s₀ Unit (Rb).unitIncZ dB root (Rb).unitSlotInc ⊤
    (obimod_cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL hN hper₁ h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL hN hper₁ h₁ h₂ hUL hNe) hcd hQs
    (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
    (RecordDatum.unitIncZ_letter (lawsb)) root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) Sw eI emb
    (exists_cellWireLetter_of_wireLetter N R' Np X E) hPA hLA hm hemb hC2 hrule

end Rule

end General

end RNatCell

end SymPlGH.Evaluation.Odd.Record
