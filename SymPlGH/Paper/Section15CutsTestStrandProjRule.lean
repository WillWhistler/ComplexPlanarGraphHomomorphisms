module

public import SymPlGH.Paper.Section15CutsTestStrandRule
public import SymPlGH.Paper.Section15CutsTestStrandWire
public import SymPlGH.Paper.Section15CutsTestProjRuleIdem

/-!
# Section 15.12, clause (T0) of Theorem 15.20 at the cell: the projection rule of the tests of the cuts

The tests of the cuts at the cell pass, on the words of wire letters, the bimodule maps realized at the bend datum
(`testLetters_projRuleOnWire_realized`: at the base the record cable of the test is the cable of the test as a cut
strand of the cell, `testCable_cableNat_bend`, and the realized maps are closed under the slot twists) and the slot
twists of the realized idempotents (`testLetters_projRuleOnWire_idemTwist`). Their passages through the fused letters
are the transports of those through the wire letters (`testLetters_fusedPasses`), so (Lemmas 15.16 and 15.17):

* `RNatCell.testStrand_projRule`: **the projection rule of the tests of the cuts at every word**, for the bimodule maps
  whose carriage to the words of wire letters is realized at the bend datum or a slot twist of a realized idempotent.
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

open scoped Notation.YB Notation.LObjY Notation.CBaseY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (Np : (openedNewCodes Dt L).Placement)
  {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

variable (Sw : (openedNewCodes Dt L).τ → Detectors.Alpha.AWords (LObjY)) {I : (openedNewCodes Dt L).τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) ((openedNewCodes Dt L).G.code t).H ℂ)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPB" => Np.bendWireFramePlacement R' xfer roots C conj keep X E false

set_option hygiene false in
local notation "PcY" => baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer))

set_option hygiene false in
local notation "fw" => RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)

include hper h₁ h₂ hU hUL in
/-- **The projection rule of the tests of the cuts on the words of wire letters for the maps realized at the bend
datum** (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17): for a reading of the fused letters whose wire letters
are `W`, `Wᵛ`, the strand of every test at every position through every word of wire letters is natural for every
bimodule map realized at the member frame placement of the bend datum with an idempotent nonzero multiple. At the base
the record cable of the test is the cable of the test as a cut strand of the cell (`testCable_cableNat_bend`), and the
realized maps are closed under the slot twists. -/
theorem testLetters_projRuleOnWire_realized (O : RecordDatum.SlotOrbit (Rb)) {Xv : RecordDatum.RecordVacua (lawsb)}
    (F : Xv.FusedLetters) (hFw : ∀ c, F.wire c → ∃ b, c = X.cellWireLetter R' E b)
    (hm : FrameChain.RelMixOpened S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hC2 : ∀ b, CutStrandC2SL Y (openedNewCodes Dt L) R' X E Sw eI emb (Y.testCutStrand b))
    (hrule : ∀ b l, StrandPinRule Y (openedNewCodes Dt L) R' Np xfer roots conj keep X E Sw eI emb
      (Y.testCutStrand b) l) :
    (Y.testLetters Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).ProjRuleOnWire F
      (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J) :=
  Y.testLetters_projRuleOnWire_of_base Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O F hFw
    (fun g {_} _ hJ => LinePlacement.ORealized.otwist
      (Np.bendWire_slotAction_realized R' xfer roots C conj keep X E false) g hJ)
    (fun b l J hJ hb c hc idem => Y.testCable_cableNat_bend (openedNewCodes Dt L) R' Np xfer roots conj keep X E hK hO
      Sw eI emb hm hemb b (hC2 b) (hrule b) (Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL b)
      (Y.testLetterPass₀_cw Dt L R' X E hK hO UL b) l J hJ hb c hc idem)

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The projection rule of the tests of the cuts at every word** (clause (T0) of Theorem 15.20, step 15.p.9.cuts;
Lemmas 15.16 and 15.17): the strand of every test of the cuts at every position passes every bimodule map with an
idempotent nonzero multiple whose carriage to the words of wire letters is realized at the member frame placement of
the bend datum or is a slot twist of the realization of an actual idempotent over the alphabet of the cell. -/
theorem testStrand_projRule (O : RecordDatum.SlotOrbit (Rb)) (Xv : RecordDatum.RecordVacua (lawsb))
    (h2 : ∀ v, Xv.pass v (fw (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Xv.pass v (fw (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL))
    (hm : FrameChain.RelMixOpened S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hC2 : ∀ b, CutStrandC2SL Y (openedNewCodes Dt L) R' X E Sw eI emb (Y.testCutStrand b))
    (hrule : ∀ b l, StrandPinRule Y (openedNewCodes Dt L) R' Np xfer roots conj keep X E Sw eI emb
      (Y.testCutStrand b) l) :
    (Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).ProjRule (fun {_} J =>
      (WFPB).ORealized R'.ι (lawsb) ((X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3).flatConj J) ∨
        IdemTwist Y (openedNewCodes Dt L) R' X E hK hO
          ((X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3).flatConj J)) :=
  by
  have hI := Y.testLetters_projRuleOnWire_idemTwist Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O
    (X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3)
  have hW := Paper.Section15Steps.TestLetters.ProjRuleOnWire.or (Y.testLetters_projRuleOnWire_realized Dt L R' Np xfer roots conj keep X E Xr hK hO UL hper h₁ h₂ hU hUL hbr Sw
    eI emb O _ (bendWireFusedLetters_wire Dt L R' X E UL hper h₁ h₂ hU hUL Xv h2 h3) hm hemb hC2 hrule) hI
  exact Paper.Section15Steps.TestLetters.projRule_of_wire _ _
    (Y.testLetters_fusedPasses Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O Xv h2 h3) hW

end RNatCell

end SymPlGH.Evaluation.Odd.Record
