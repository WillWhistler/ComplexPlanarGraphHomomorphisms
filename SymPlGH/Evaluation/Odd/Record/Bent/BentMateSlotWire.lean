module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMatesCommAt
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceMatesAll
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation
public import SymPlGH.Evaluation.Odd.Record.BendWireFusedPairings
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Evaluation.Odd.Record.HostOPairing
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The genuine dual pieces of the bent datum as the mirrors of the slot pieces, from the wire readings
(Section 15)

Lemma 15.23 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

When the letters of the bent datum are read on the words of wire letters by the wire readings (`wireFl`, `wireφ`), the
nested pairing of `[Wᵛ, W]` is the cup of each letter carried by its readings (`bendWireSelfPairing_coevaluation`);
on the other side no letter is read (`wireFl` never gives `[W, Wᵛ]`). So at every atom the cut genuine dual piece of
each reader slot is the adjoint of the mate of the cut piece of the slot, for the pairings of `Wᵛ` and `W` by their
cups and caps (`RNatCell.BentCellPremises.mateSlots_of_wire`).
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

open scoped Notation.tyK

open scoped Notation.Pck Notation.Zb_sd Notation.PHv Notation.mv

open scoped Notation.pj_mj Notation.atC Notation.RL Notation.P₁W_P₂W

/-- **The pairing of the dual of a letter with the letter by the cup and the cap of the dual letter** is the snake
pairing of the dual letter. -/
theorem dualLetter_P_eq (snakeW : (Rb).Snake) :
    P₂W = RecordDatum.letterSnakePairing (lawsb) snakeW ((Rb).dual dW) :=
  exactPairingCongr_eqToIso_self _ _ _

/-- **No letter is read on the fused pair word of the side `false`** by the wire readings. -/
theorem wireFl_ne_sideFalse (c : Fin (Rb).letters) :
    X.wireFl R' E c ≠ [RecordDatum.fusedX (Rb) dW false, RecordDatum.fusedY (Rb) dW false] := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun l => l.elim0) j) b) i) c <;> intro h2
  · exact (by decide : (1 : ℕ) ≠ 2) (congrArg List.length (show [RecordDatum.wire] = _ from h2))
  · exact (by decide : (1 : ℕ) ≠ 2) (congrArg List.length (show [RecordDatum.wireDual] = _ from h2))
  · exact Fin.succ_ne_zero _ (List.cons.inj (show [RecordDatum.wireDual, RecordDatum.wire] = _ from h2)).1
  · exact Fin.succ_ne_zero _ (List.cons.inj (show [RecordDatum.wireDual, RecordDatum.wire] = _ from h2)).1

set_option maxHeartbeats 800000 in
include Np in
/-- **The cup of the nested pairing of the fused pair word of each side is the cup of a letter carried by its
readings**, for letters read by the wire readings: on the side `true` the nested pairing of `[Wᵛ, W]`, and on the
side `false` no letter is read. -/
theorem BentCellPremises.matePairs_of_wire (B : BentCellPremises cell Np R' X E) (snakeW : (Rb).Snake)
    {U : Matrix (Fin q) (Fin q) ℂ} (hU : U * Uᴴ = 1) {UL : Matrix (Fin q) (Fin q) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)
    (hφ : (X.adjoinWireDatum E false).OBimod (RL) (X.fusedSourceIso R' E (RL) UL))
    (hfl' : ∀ c, B.Fl.fl c = X.wireFl R' E c) (hφ' : ∀ c, HEq (B.Fl.φ c) (X.wireφ R' E (RL) UL c))
    (s : Bool) (c c' : Fin (Rb).letters) (he : (Rb).dual c = c')
    (h : B.Fl.fl c = [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s])
    (h' : B.Fl.fl c' = [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s]) :
    (RecordDatum.fusedSelfPairing dW P₁W P₂W s).coevaluation' =
      RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl (congrArg (fun x => [c, x]) he)
          (RecordDatum.ocup (lawsb) c)) ≫
        (RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl h (B.Fl.φ c)) ⊗ₘ
          RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl h' (B.Fl.φ c'))) := by
  have h2 : X.wireFl R' E c = [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s] := (hfl' c).symm.trans h
  have h2' : X.wireFl R' E c' = [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s] :=
    (hfl' c').symm.trans h'
  have a1 : RecordDatum.ocast (Rb) rfl h (B.Fl.φ c) = RecordDatum.ocast (Rb) rfl h2 (X.wireφ R' E (RL) UL c) :=
    eq_of_heq ((RecordDatum.heq_ocast _ _ _).trans ((hφ' c).trans
      (RecordDatum.heq_ocast (R := Rb) rfl h2 (X.wireφ R' E (RL) UL c)).symm))
  have a2 : RecordDatum.ocast (Rb) rfl h' (B.Fl.φ c') = RecordDatum.ocast (Rb) rfl h2' (X.wireφ R' E (RL) UL c') :=
    eq_of_heq ((RecordDatum.heq_ocast _ _ _).trans ((hφ' c').trans
      (RecordDatum.heq_ocast (R := Rb) rfl h2' (X.wireφ R' E (RL) UL c')).symm))
  rw [a1, a2]
  cases s
  · exact absurd h2 (wireFl_ne_sideFalse c)
  · rw [dualLetter_P_eq]
    kernel_exact X.bendWireSelfPairing_coevaluation R' E snakeW hU hUL hφ c c' he h2 h2'

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
