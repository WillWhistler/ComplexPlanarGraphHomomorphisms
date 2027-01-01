module

public import SymPlGH.Paper.Section15CutsTestStrandProjRule
public import SymPlGH.Paper.Section15PieceTransportCuts
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs

/-!
# Lemma 15.72(iii) at the cell with the tests of the cuts

The printed `𝒞` at the cell is tested on the lifts of the parts of grade zero of the two-letter strings at the positions
of a slot orbit (`RNatCell.twoLetterTests`), passed through the letters by the strand of the tests of the cuts
(`RNatCell.testStrand`). For a lawful wire cell at the bend datum whose vacua pass the fused letters by the transported
passages through the wire letters and have the projection rule on the words of wire letters for the maps realized at
the bend datum, at a record frame (whose field splits the centre, Lemma 15.19), the projection rule of the tests
(`RNatCell.testStrand_projRule`) puts every realisable central projection in `𝒞`, and every clause of (iii) holds
(`RNatCell.lemma_15_72_iii_cellTests`).

Paper: Lemma 15.72(iii); step 15.cuts; clause (CU); step 15.p.9.cuts; Lemma 15.19.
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
open SymPlGH.Paper.Section15Steps (LiftTests TestLifts TestScalar IsPrintedCutUnder)
open RecordDatum (ocut rcut oid ocast)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.YB _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY Notation.CBaseY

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

set_option hygiene false in
local notation "Fb" => X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Cw.vacua h2 h3

set_option hygiene false in
local notation "TT" => Y.twoLetterTests Dt L R' X E Xr hK hO hbr O

set_option hygiene false in
local notation "QT" => Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **Lemma 15.72(iii) at the cell with the tests of the cuts** (clause (CU); step 15.p.9.cuts; Lemma 15.19): at a
record frame of the cell, for a lawful wire cell `Cw` at the bend datum whose vacua pass the fused letters by the
transported passages through the wire letters and have the projection rule on the words of wire letters for the maps
realized at the bend datum, with the tests on the two-letter parts at the positions of a slot orbit `O` and the strand of the tests
of the cuts: on the lifts of the hosts and the tests (`TestLifts.generators`) the printed `𝒞` is the algebra of the
scalars with the tests, and for the lifts `G` of any family of objects of grade zero containing them:

* the finite test: a central element lies in `𝒞` as soon as its two actions agree on the hosts and on the tests;
* `𝒞` is a commutative algebra closed under adjoints;
* it contains every realisable central projection (a central idempotent whose cut of the empty word, carried to the
  words of wire letters, is realized at the bend datum), and the closed diagrams of the lifts;
* the two actions of each of its elements agree on `𝒩 ⊗ X`, the sum of the parts `p_c X^♮_c` (L3);
* for a realisable central projection `k` the cuts under `k` are finitely many orthogonal central projections with the
  sum `k`, each in `𝒞`, and every element of `𝒞` and every closed diagram of the lifts is a scalar on each of them. -/
theorem lemma_15_72_iii_cellTests
    {l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))} {r₀' : Fin (Fintype.card (Cd.X (Sum.inl true)))} {q' : ℕ}
    {CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q'}
    {PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'}
    (hF : RNatFrameFacts Y Np R' l₀' r₀' X E CL PF)
    (O : RecordDatum.SlotOrbit (Rb)) {Cw : RecordDatum.WireCell (lawsb)} (hC : Cw.Laws)
    (h2 : ∀ v, Cw.vacua.pass v (fw (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Cw.vacua.pass v RecordDatum.wireDual) (Cw.vacua.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Cw.vacua.pass v (fw (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Cw.vacua.pass v RecordDatum.wireDual) (Cw.vacua.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL))
    (hw : Cw.vacua.ProjRuleOn (Fb).wire (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J))
    (hm : FrameChain.RelMixOpened S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed (PcY) emb
      (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hC2 : ∀ b, CutStrandC2SL Y (openedNewCodes Dt L) R' X E Sw eI emb (Y.testCutStrand b))
    (hrule : ∀ b l, StrandPinRule Y (openedNewCodes Dt L) R' Np xfer roots conj keep X E Sw eI emb
      (Y.testCutStrand b) l) :
    -- on the lifts of the hosts and the tests, `𝒞` is the algebra of the scalars with the tests
    (∀ z, (TestLifts.generators (RecordDatum.WireCell.lifts Cw) (TT) (RecordDatum.WireCell.lifts_laws hC)).InPrintedC z ↔
      TestScalar (RecordDatum.WireCell.lifts Cw) (TT) z) ∧
    ∀ G : TestLifts (RecordDatum.WireCell.lifts Cw) (TT),
    -- the finite test
    (∀ z, G.InPrintedC z ↔ TestScalar (RecordDatum.WireCell.lifts Cw) (TT) z) ∧
    -- a commutative algebra closed under adjoints
    (G.InPrintedC (Rb).unit ∧ G.InPrintedC 0 ∧
      (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC (z + z')) ∧
      (∀ (c : X.L.K) z, G.InPrintedC z → G.InPrintedC (c • z)) ∧
      (∀ z z', G.InPrintedC z → G.InPrintedC z' → G.InPrintedC ((Rb).prod z z')) ∧
      (∀ z, G.InPrintedC z → G.InPrintedC ((Rb).star z)) ∧
      (∀ z z', G.InPrintedC z → (Rb).prod z z' = (Rb).prod z' z)) ∧
    -- every realisable central projection
    (∀ z, (Rb).IsCentral z → (Rb).prod z z = z →
      (WFPB).ORealized R'.ι (lawsb) ((Fb).flatConj (ocut (Rb) z (oid (lawsb) []))) → G.InPrintedC z) ∧
    -- the closed diagrams of the lifts
    (∀ f : (Rb).OMap [] [], (RecordDatum.WireCell.lifts Cw).NeutralMap (U := []) (U' := []) f →
      (∀ i, (QT).Nat i f) → ∃ z, G.InPrintedC z ∧ f = ocut (Rb) z (oid (lawsb) [])) ∧
    -- the two actions agree on `𝒩 ⊗ X`
    (∀ z, G.InPrintedC z → ∀ {u : List (Fin (Rb).letters)} {ι : Type} (s : Finset ι) (c : ι → (Rb).Reg → X.L.K),
      (∀ j ∈ s, G.InPrintedC (c j)) → ∀ (o : ι → G.O) (hu : ∀ j, G.word (o j) = u) {P : (Rb).OMap u u},
      P = ∑ j ∈ s, ocut (Rb) (c j) (ocast (Rb) (hu j) (hu j) (G.lift (o j))) → ocut (Rb) z P = rcut (lawsb) z P) ∧
    -- the cuts under a realisable central projection
    (∀ k, (Rb).IsCentral k → (Rb).prod k k = k →
      (WFPB).ORealized R'.ι (lawsb) ((Fb).flatConj (ocut (Rb) k (oid (lawsb) []))) →
      ∃ S : Finset ((Rb).Reg → X.L.K), (∀ e, e ∈ S ↔ IsPrintedCutUnder (RecordDatum.WireCell.lifts Cw) (TT) k e) ∧
        k = ∑ e ∈ S, e ∧
        (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → (Rb).prod e e' = 0) ∧
        (∀ e ∈ S, G.InPrintedC e ∧ (Rb).star e = e ∧ (Rb).prod e e = e ∧ e ≠ 0) ∧
        (∀ e ∈ S, ∀ z, G.InPrintedC z → ∃ c : X.L.K, (Rb).prod e z = c • e) ∧
        (∀ e ∈ S, ∀ f : (Rb).OMap [] [], (RecordDatum.WireCell.lifts Cw).NeutralMap (U := []) (U' := []) f →
          (∀ i, (QT).Nat i f) → ∃ c : X.L.K, ocut (Rb) e f = c • ocut (Rb) e (oid (lawsb) []))) := by
  have hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a := fun a h => hF.atoms a h
  refine ⟨TestLifts.generators_inPrintedC_iff (RecordDatum.WireCell.lifts_laws hC), fun G => ?_⟩
  exact TestLifts.lemma_15_72_iii hC hmin G hw (QT)
    (Y.testStrand_projRule Dt L R' Np xfer roots conj keep X E Xr hK hO UL hper h₁ h₂ hU hUL hbr Sw eI emb O Cw.vacua
      h2 h3 hm hemb hC2 hrule) (fun _ h => Or.inl h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
