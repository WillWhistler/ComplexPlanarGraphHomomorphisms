module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRule
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Paper.Section15CutsTestStrandCellTest

/-!
# Section 15.12, clause (T0) at the cell: the projection rule of the tests for the maps realized at the bend datum

The record strand of the test of a side through the record word of a list of letters of the wire is the record cable
of the test as a cut strand of the cell (`letterCable_testCab`, `testCutStrand_pass_wireList`), so the rule of the
cable of a cut strand for the bimodule maps realized at the bend datum (`strandCable_cableNat_bend`) is the rule of the
test at the base (`testCable_cableNat_bend`).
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

open scoped Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Rb_2 Notation.lawsb_2 Notation.WFPB_2 Notation.cwe_cwd
  Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.CTY

variable (Sw : N.τ → Detectors.Alpha.AWords (LObjY)) {I : N.τ → Type} [∀ t, Fintype (I t)]
  [∀ t, DecidableEq (I t)] (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)


include Np in
/-- **The record strand of the test of a side through a word of the wire is natural for every bimodule map of the word
realized at the bend datum with an idempotent nonzero multiple** (clause (T0), Lemma 15.16): the rule of the cable of
the test as a cut strand of the cell. -/
theorem testCable_cableNat_bend
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (b : Bool) (hC2 : CutStrandC2SL Y N R' X E Sw eI emb (Y.testCutStrand b))
    (hrule : ∀ l, StrandPinRule Y N R' Np xfer roots conj keep X E Sw eI emb (Y.testCutStrand b) l)
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c]) ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)))
    (hpass : ∀ c, pass (X.cellWireLetter R' E c) = Y.testWirePass N R' X E hK hO b c)
    (l : List Bool) (J : (Rn).OMap (cwd (wireListWord Y l)) (cwd (wireListWord Y l)))
    (hJ : (WFPB).ORealized R'.ι (lawsb) J) (hb : (Rn).OBimod (RLaws) J) (c : X.L.K) (hc : c ≠ 0)
    (idem : RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J) :
    RecordDatum.CableNat (RLaws) (RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass
      (cellWord Y N R' X E (wireListWord Y l))) J := by
  rw [letterCable_testCab Y N R' X E hK hO b pass hpass l]
  have h := strandCable_cableNat_bend Y N R' Np xfer roots conj keep X E hK hO Sw eI emb hm hemb
    (Y.testCutStrand b) hC2 hrule l J hJ hb c hc idem
  unfold strandCable at h
  rwa [realNatAt_congr Y N R' X E hK hO (Y.testCutStrand_pass_wireList b l) _
    (cutCab_actual Y (Y.twoLetterPartHom b) (Y.twoLetterPartHom_actual b) (Y.testPassMap b)
      (Y.testPassMap_actual b) l) _ _] at h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
