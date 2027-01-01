module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMateSlotWire
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMatesCommAtMem
public import SymPlGH.Evaluation.Odd.Record.MatePieceMirrorMem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The genuine dual pieces at the members as the mirrors of the slot pieces at the transported members, from the wire
readings (Lemma 15.17, Lemma 15.23)

Lemma 15.23 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

When the letters of the bent datum are read on the words of wire letters by the wire readings, the nested pairing of
`[Wᵛ, W]` is the cup of each letter carried by its readings (`RNatCell.BentCellPremises.matePairs_of_wire`). At every
member `e` of a lawful member family and every member `e'` to which the mate of the reader of the slot piece carries
`e`, the cut genuine dual piece at `e` is the adjoint of the mate of the cut slot piece at `e'`
(`RNatCell.BentCellPremises.mateSlotsMem_of_wire`), the premise `hmate` of
`RNatCell.BentCellPremises.matesCommLeftMem_of_twistedMirrorsAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record


open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_WFPB_etc Notation.Rb Notation.lawsb
  Notation.wW Notation.dW Notation.HW Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}
open scoped Notation.Zb_sd Notation.pj_mj Notation.RL Notation.P₁W_P₂W

set_option maxHeartbeats 800000 in
include Np in
/-- **The cut genuine dual piece at each member is the mirror of the cut slot piece at the transported member**
(Section 15), for letters read by the wire readings and a lawful member family. -/
theorem BentCellPremises.mateSlotsMem_of_wire (B : BentCellPremises cell Np R' X E) (snake : (Ib).datum.Snake)
    (hsb : (Ib).datum.StandardBends) (snakeW : (Rb).Snake)
    {U : Matrix (Fin q) (Fin q) ℂ} (hU : U * Uᴴ = 1) {UL : Matrix (Fin q) (Fin q) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)
    (hφ : (X.adjoinWireDatum E false).OBimod (RL) (X.fusedSourceIso R' E (RL) UL))
    (hfl' : ∀ c, B.Fl.fl c = X.wireFl R' E c) (hφ' : ∀ c, HEq (B.Fl.φ c) (X.wireφ R' E (RL) UL c))
    (hdual : ∀ a, (Rb).dual (baseW a) = baseW a)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) (hMb : MemberLaws R' X E Mb) :
    ∀ (c₀ e e' : (Rb).Reg → (Ib).L.K), Mb c₀ e → Mb c₀ e' →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), ocut (Rb) e (rdW mj) ≠ 0 →
      RecordDatum.ocut (Rb) e (RecordDatum.mateLetter (lawsb) _ (rdW pj)) =
        RecordDatum.rcut (lawsb) e' (RecordDatum.mateLetter (lawsb) _ (rdW pj)) →
      ∃ hs : sd pj = sd mj,
      mateAdjoint (RecordDatum.wordDagger (lawsb))
          (RecordDatum.fusedSelfPairing dW P₁W P₂W (sd mj)) (RecordDatum.fusedSelfPairing dW P₁W P₂W (sd mj))
          (eqToHom (congrArg (fun s => Zb s) hs).symm ≫
              (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫
              RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e' (rdW pj)) ≫
              RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl pj)) ≫ eqToHom (congrArg (fun s => Zb s) hs)) =
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl mj)) ≫
            RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW mj)) ≫
            RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl mj)) :=
  fun c₀ e e' he he' b j _ htr =>
    RecordDatum.RecordVacua.FusedLetters.mateAdjoint_slotPiece_mate_of_transport (hW := hWb) B.Fl dW snake hsb
      snakeW B.hfl (hMb.central c₀ e he) (MemberLaws.star R' X E hMb he) (hMb.central c₀ e' he') hdual P₁W P₂W
      (B.matePairs_of_wire snakeW hU hUL hφ hfl' hφ') b j htr

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
