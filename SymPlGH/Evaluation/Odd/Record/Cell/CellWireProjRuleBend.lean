module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePhys
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the host of the cell at the bend datum (Lemma 15.16)

Lemma 15.16 (the projection rule for the passages of the vacua, for the actual bimodule
projections), Section 15 (the slot orbit), Lemmas 13.27, 15.16, 15.17 and 17.24.

The maps realized at the member frame placement of the bend datum are closed under the slot twists, the slot action
being realized there (`bendWire_slotAction_realized`). So the host of the cell at the bend datum with the wire
(`cellWireCell`) satisfies the projection rule on the words of the letters of the wire for the bimodule maps realized
there (`RNatCell.cellWireCell_projRule`): from the rule for the host through the rules for the two vacuum lifts
(`cellWireCell_projRule_of_lifts`), each given by the rule of its single-lift cable and the presentation identity
(`liftCables_cableNat_bend`).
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
  Notation.BraidedY Notation.cwe_cwd Notation.rw

set_option hygiene false in
local notation "RA" => realNatAt Y N R' X (Eb) hK hO


open scoped Notation.Rb_2 Notation.lawsb_2

section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}
  (K : CellWordCode Y (BraidedY).hostDetector.obj e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj ⟶
    Detectors.Alpha.aread (AlphY).obj (BraidedY).hostDetector.obj}
  (Pp : LetterPasses (AlphY) (BraidedY).hostDetector.obj e.hom Pi mu.hom u.hom)
  (hP : ∀ b, (Pp.pass b).map = ((BraidedY).hostDetector.pass (FreeMonoidalCategory.of (Sum.inl b))).hom)
  (hNe : CellNatural Y N R' X (Eb) e) (hNm : CellNatural Y N R' X (Eb) mu) (hNu : CellNatural Y N R' X (Eb) u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (pass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++ [c])
    ([c] ++ cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj))
  (hpass : ∀ b, pass₀ (cw b) = cellHostWirePass Y N R' X (Eb) hK hO K Pp b)
  (X₀ : (Rb).OMap (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++
      cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj)
    (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj ++ cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj))
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj)) (s₀ : ι → (Rb).Reg → X.L.K)
  (Inc : Type) (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hp : ∀ c, (Rb).OBimod (lawsb) (pass₀ c)) (hX : (Rb).OBimod (lawsb) X₀)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X (Eb) hK hO K) (cellHostMul Y N R' X (Eb) hK hO K)
    (cellHostUnit Y N R' X (Eb) hK hO K) X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X (Eb) hK hO K) =
    cellHostMul Y N R' X (Eb) hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')


open scoped Notation.WFPB_2 Notation.PcY

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

include Np in
include hP hpass in
/-- **The projection rule for the host of the cell at the bend datum** (Lemma 15.16): the
cables of the vacua of the host of the cell through the words of the letters of the wire are natural for the bimodule
maps realized at the member frame placement of the bend datum with an idempotent nonzero multiple, from the rule of
the single-lift cables of the two vacuum lifts and the presentation identity, for a projection natural for the
passages of the extra words, the realized identity of the strand word of the lift `true` and its record cables being
right-linear. -/
theorem cellWireCell_projRule {Aw : Fin (Rn).letters → Prop} (hAw : ∀ c, Aw c → ∃ b, c = cw b)
    (hPA : (Rn).OLin (RLaws) (realNat Y N R' X (Eb) hK hO (𝟙 (StrandY true).obj) ((EActY).id_mem _)))
    (hLA : ∀ l, (Rn).OLin (RLaws) (liftCable Y N R' X (Eb) hK hO true l))
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hC2 : ∀ x, CellC2SL Y N R' X (Eb) Sw eI emb x)
    (hrule : ∀ x l, CellPinRule Y N R' Np xfer roots conj keep X E Sw eI emb x l) :
    (cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup hp hX hcd hQs
      z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).vacua.ProjRuleOn Aw
      (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J) :=
  cellWireCell_projRule_of_lifts Y N R' X (Eb) hK hO K Pp hP hNe hNm hNu O A pass₀ hpass X₀ c₀ s₀ Inc z dB root
    slotInc slotGroup hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj
    hAw (fun g {_} _ hJ => LinePlacement.ORealized.otwist
      (Np.bendWire_slotAction_realized R' xfer roots C conj keep X E false) g hJ) hPA hLA
    (liftCables_cableNat_bend Y N R' Np xfer roots conj keep X E hK hO Sw eI emb hm hemb hC2 hrule)

end Rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
