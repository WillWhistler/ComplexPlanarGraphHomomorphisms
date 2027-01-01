module

public import SymPlGH.Paper.Section15CutsTestStrandRule
public import SymPlGH.Paper.Section15CutsTestStrandWire
public import SymPlGH.Paper.Section15CutsTestStrandProjRule

/-!
# Section 15.12, clause (T0) at the cell: the rule of the tests on the words of wire letters, for natural tests

For tests natural for the passages of the extra words (`TestNaturals`), the strand of every test of the cuts at every
position through every word of the wire letters `W`, `Wᵛ` is natural for every bimodule map of a class closed under the
slot twists with an idempotent nonzero multiple, when the record cables of the realized tests of the two sides at the
base are (`testLettersN_cableNat_wire`); for the maps realized at the member frame placement of the bend datum this is
the rule of the cable of the test as a cut strand of the cell (`testLettersN_cableNat_wire_realized`, from (C2) at the
single-strand cable of the test and its pin rule; Lemmas 15.16 and 15.17).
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
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hn : Y.TestNaturals Dt L R' X E)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "PR" => Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO

set_option hygiene false in
local notation "TP" => Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL

set_option hygiene false in
local notation "WFPB" => Np.bendWireFramePlacement R' xfer roots C conj keep X E false

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The rule of the tests of the cuts on the words of wire letters from the rule at the base**, for tests natural for
the passages of the extra words (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17): for a class of maps closed under
the slot twists, the strand of every test at every position through every word of the wire letters `W`, `Wᵛ` is natural
for every bimodule map of the class with an idempotent nonzero multiple, when the record cables of the realized tests
of the two sides at the base through the record words of the lists of `W`, `Wᵛ` are. -/
theorem testLettersN_cableNat_wire (O : RecordDatum.SlotOrbit (Rb))
    {Act : ∀ {w : List (Fin (Rb).letters)}, (Rb).OMap w w → Prop}
    (hAct : ∀ (g : (Rb).Perms) {w : List (Fin (Rb).letters)} (J : (Rb).OMap w w), Act J →
      Act (RecordDatum.otwist (lawsb) g J))
    (hbase : ∀ (b : Bool) (l : List Bool)
      (J : (Rn).OMap (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))
        (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))),
      Act J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (RecordDatum.letterCable (RLaws) ((PR) b) ((TP) b)
            (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))) J)
    (i : (Y.twoLetterTestsN Dt L R' X E hK hO hn O).ι) (u : List (Fin (Rb).letters))
    (hu : ∀ c ∈ u, X.WireLetter R' E c) (J : (Rb).OMap u u) (hJ : Act J) (hb : (Rb).OBimod (lawsb) J) (c : X.L.K)
    (hc : c ≠ 0) (idem : RecordDatum.ocomp (lawsb) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (lawsb)
      ((Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hn O).strand.pass i u) J := by
  have hPR : (Rb).LeftLinear ((PR) i.2) :=
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hn i.2)).1
  refine Paper.Section15Steps.TestLetters.cableNat_otwist _ i hPR ((TP) i.2) (O.shift i.1) rfl (fun _ => rfl) J hb c
    hc idem ?_
  intro J' hb' idem' hJJ
  have hA : Act J' := by
    have h := hAct (O.shift i.1)⁻¹ J hJ
    rwa [hJJ, ← RecordDatum.otwist_mul, inv_mul_cancel, RecordDatum.otwist_one (lawsb) hb'.1] at h
  obtain ⟨l, rfl⟩ := exists_eq_cellWord_wireListWord Y (openedNewCodes Dt L) R' X E
    (exists_cellWireLetter_of_wire Dt L R' X E) u hu
  have h := hbase i.2 l J' hA (X.unbend_obimod E false hb') c hc idem'
  unfold RecordDatum.CableNat at h ⊢
  simp only [ocomp_bendDatum_eq, otensor_bendDatum_eq, oid_bendDatum_eq, letterCable_bendDatum_eq]
  exact h

variable (Sw : (openedNewCodes Dt L).τ → Detectors.Alpha.AWords (LObjY)) {I : (openedNewCodes Dt L).τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) ((openedNewCodes Dt L).G.code t).H ℂ)

set_option hygiene false in
local notation "PcY" => baseCar (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer))

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The rule of the tests of the cuts on the words of wire letters for the maps realized at the bend datum**, for
tests natural for the passages of the extra words (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17): the strand of
every test at every position through every word of the wire letters `W`, `Wᵛ` is natural for every bimodule map realized
at the member frame placement of the bend datum with an idempotent nonzero multiple, from (C2) at the single-strand
cable of the test of each side and its pin rule (`testCable_cableNat_bend`); the realized maps are closed under the slot
twists. -/
theorem testLettersN_cableNat_wire_realized (O : RecordDatum.SlotOrbit (Rb))
    (hm : FrameChain.RelMixOpened S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hC2 : ∀ b, CutStrandC2SL Y (openedNewCodes Dt L) R' X E Sw eI emb (Y.testCutStrand b))
    (hrule : ∀ b l, StrandPinRule Y (openedNewCodes Dt L) R' Np xfer roots conj keep X E Sw eI emb
      (Y.testCutStrand b) l)
    (i : (Y.twoLetterTestsN Dt L R' X E hK hO hn O).ι) (u : List (Fin (Rb).letters))
    (hu : ∀ c ∈ u, X.WireLetter R' E c) (J : (Rb).OMap u u) (hJ : (WFPB).ORealized R'.ι (lawsb) J)
    (hb : (Rb).OBimod (lawsb) J) (c : X.L.K) (hc : c ≠ 0)
    (idem : RecordDatum.ocomp (lawsb) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (lawsb)
      ((Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hn O).strand.pass i u) J :=
  Y.testLettersN_cableNat_wire Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hn O
    (Act := fun {_} J => (WFPB).ORealized R'.ι (lawsb) J)
    (fun g {_} _ hJ => LinePlacement.ORealized.otwist
      (Np.bendWire_slotAction_realized R' xfer roots C conj keep X E false) g hJ)
    (fun b l J hJ hb c hc idem => Y.testCable_cableNat_bend (openedNewCodes Dt L) R' Np xfer roots conj keep X E hK hO
      Sw eI emb hm hemb b (hC2 b) (hrule b) (Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL b)
      (Y.testLetterPass₀_cw Dt L R' X E hK hO UL b) l J hJ hb c hc idem)
    i u hu J hJ hb c hc idem

end RNatCell

end SymPlGH.Evaluation.Odd.Record
