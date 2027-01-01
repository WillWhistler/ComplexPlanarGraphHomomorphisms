module

public import SymPlGH.Evaluation.Odd.Record.RecordWordRealize
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie
public import SymPlGH.Evaluation.Odd.Codes.FrobPairPass
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Evaluation.Odd.Fine.CarrierWords
public import SymPlGH.Evaluation.Odd.Record.ActualOverField
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPieceB
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob

/-!
# Bracketed words of letters read as record words (Section 15)

Lemma 15.17 (the realisation `F_R(X)` of the transported objects at the regular reference),
Section 15 (the structural maps lift to the transported objects), Lemma 13.19 (the opening of a carrier; the
passage through a word is the successive passage through its letters), Lemma 15.23 (the entries lie
in a number field).

A bracketed word `w` of letters, each read as a letter of a record datum through `wl`, is read as the record word
`wordList wl w` (the brackets dropped), on the coordinates of `w` (`wordListEquiv`, from coordinates `eL` of the
letters). The passage of the record through `wordList wl w` is the passage through the bracketed word of the passages
through the letters (`wordPassC_wordList`). So the passage through every such word is the compressed passage of the
carrier of the word as soon as it is at the letters: for a family of codes of Section 13 (`wordPass_wordList`, with the
carriers of bracketed words `Fine.wordCar`) and at a frame of codes of Section 13 (`frobWordPass_wordList`, with the
carriers of bracketed words `frobWordCar`). The members of the bank of the cell of a support pair are over every field
containing the field of the presentation (`RNatCell.bank_overL`).

At the datum with the wire on the left shore, the letters `W` and `Wᵛ` of the cell are read at the wire letter and at
the dual wire letter (`ResolvedChargedData.cellWireLetter`, on the coordinates of their charged letters `cellWireCoord`),
with the carriers of their charged letters `W_1` and `W_{N-1}` (`cellWireCarrier`, `cellWireCarrier_pass`); the passage
through every word in them is the passage of the Frobenius frame through the carrier of the word (`cellWire_letterTie`,
`cellWire_wordTie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Frames.CodeFamily (extSort)
open SymPlGH.Decision.Spaces (Word)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### The passage through a bracketed word -/

section Tree

variable {Lc : Type} {Yc : Lc → Type} [∀ a, Fintype (Yc a)] [∀ a, DecidableEq (Yc a)] {U : Type} [Fintype U]
  [DecidableEq U]

end Tree

/-! ### Bracketed words read as record words -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} {Lc : Type} (wl : Lc → Fin Rr.letters)

/-- **The record word of a bracketed word** of letters read through `wl`: the brackets dropped. -/
def wordList : Word Lc → List (Fin Rr.letters)
  | .empty => []
  | .letter a => [wl a]
  | .tensor u v => wordList u ++ wordList v

variable {Yc : Lc → Type} [∀ a, Fintype (Yc a)] [∀ a, DecidableEq (Yc a)]
  (eL : ∀ a, Fin (Rr.letterDim (wl a)) ≃ Yc a)

/-- **The coordinates of a one-letter record word** as those of the bracketed letter. -/
def letterEquiv (a : Lc) : WordIdx Rr.letterDim [wl a] ≃ Yc a := (Equiv.prodPUnit _).trans (eL a)

variable (laws : Rr.Laws)

/-- **The passage of the record through a letter**, on the coordinates of the bracketed letter. -/
def letterPassC (a : Lc) : Matrix (Yc a × Rr.Reg) (Rr.Reg × Yc a) ℂ :=
  ((Rr.wordPassC laws [wl a]).c).submatrix (Equiv.prodCongr (letterEquiv wl eL a).symm (Equiv.refl _))
    (Equiv.prodCongr (Equiv.refl _) (letterEquiv wl eL a).symm)

end RecordDatum

/-! ### The members of the bank of the cell over a field of the record -/

namespace RNatCell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (X : RNatCell S C finite)

/-- **The members of the bank of the cell are over every field containing the field of the presentation**
Lemmas 15.23 and 17.24: the class charts and the fine incidences have entries `0`, `1` and `(√n)⁻¹`, `n ≤ q`. -/
theorem bank_overL {Lf : ExactFieldPresentation} (φ : D.presentation.field.K → Lf.K)
    (hφ : ∀ x, Lf.complexEmbedding (φ x) = D.presentation.field.complexEmbedding x)
    (u v : Word _)
    (M : Matrix (S.outer.Tup X.O.sort × Fine.wordTy (baseY _ (shoreFine X.M X.xfer (rightFine X.M X.xfer))) v)
      (S.outer.Tup X.O.sort × Fine.wordTy (baseY _ (shoreFine X.M X.xfer (rightFine X.M X.xfer))) u) ℂ)
    (hM : M ∈ (baseFrameBank (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M)) (shoreFine X.M X.xfer
      (rightFine X.M X.xfer)) X.xfer C X.positive X.conj X.keep X.roots finite X.O.sort).mem u v) :
    MatOverL Lf M :=
  MatOverL.of_field φ hφ (matOverL_baseFrameBank (shoreCharged X.M (mirrorR1 X.M) (mirrorRv X.M))
    (shoreFine X.M X.xfer (rightFine X.M X.xfer)) X.xfer C X.positive X.conj X.keep X.roots finite X.O.sort
    (matOverL_shoreFine_J X.M X.xfer X.roots) u v M hM)

end RNatCell

/-! ### The letters of the cell at the Frobenius frame -/

namespace ResolvedChargedData

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Even.Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The letters of the cell at the datum with the wire** (Lemma 13.19 and Section 15, the carriers `W = W_1` and
`Wᵛ = W_{N-1}` of the left shore): `W` (`false`) at the wire letter, whose charged letter `l(false, 1)` has the carrier
`W_1`, and `Wᵛ` (`true`) at the dual wire letter, whose charged letter `l(false, -1)` has the carrier `W_{N-1}`. -/
def cellWireLetter : Bool → Fin (X.adjoinWireDatum E false).letters
  | false => (0 : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2))
  | true => (1 : Fin ((X.fusedSys E.srt E.rs E.readerL).letters + 2))

/-- **The coordinates of a letter of the cell at the datum with the wire**: those of its charged letter. -/
def cellWireCoord : ∀ b : Bool, Fin ((X.adjoinWireDatum E false).letterDim (X.cellWireLetter R E b)) ≃ Fin qP
  | false => (X.adjoinWireCoord E false 0).trans (Equiv.prodPUnit (Fin qP))
  | true => (X.adjoinWireCoord E false 1).trans (Equiv.prodPUnit (Fin qP))

/-- **The carrier of a letter of the cell at the Frobenius frame** (Lemma 13.19): the carrier of its letter of the datum
with the wire, on the coordinates of its charged letter. -/
def cellWireCarrier (b : Bool) : F.Carrier (Fin qP) :=
  (X.adjoinWireLetterCarrier R E false (X.cellWireLetter R E b)).ofEquiv (X.cellWireCoord R E b).symm

/-- **The charged letter of a letter of the cell**: the wire letter `l(false, 1)` for `W`, the dual wire letter
`l(false, -1)` for `Wᵛ`. -/
theorem adjoinWirePairOf_cellWireLetter (b : Bool) :
    X.adjoinWirePairOf E false (X.cellWireLetter R E b) =
      [Charged.dletter period false (cond b Degree.negOne (-Degree.negOne))] := by
  cases b
  · exact congrArg (fun x => [Charged.dletter period false x]) Degree.neg_negOne_eq.symm
  · exact congrArg (fun x => [x]) ((X.dual_wireLetter false).trans (congrArg _ Degree.neg_one_eq))

/-- **The carriers of the letters of the cell are the carriers `W_1` and `W_{N-1}` of the left shore** (Section 15):
`W_u` at the charge `u = 1` for `W` and `u = -1` for `Wᵛ`, on the coordinates of the one-letter word. -/
theorem cellWireCarrier_pass (b : Bool) (t : σ) :
    (X.cellWireCarrier R E b).pass t = reindexCarrierPassage (Equiv.prodPUnit (Fin qP)).symm
      (successiveCarrierPassage ((W (cond b (-1 : ZMod period) 1).val).pass t)
        ((FrobCodeFamily.Carrier.unitC F).pass t)) := by
  cases b
  · have hc : chargedSel period V W (Charged.chargeOf period
        (Charged.dletter period false (ExpansionTable.pairDegV period false))) = W (1 : ZMod period).val := by
      rw [Charged.chargeOf_dletter]
      show chargedSel period V W (Charged.letter period false (1 : ZMod period)) = _
      unfold chargedSel
      rw [Charged.letterEquiv_letter]
      rfl
    ext ⟨y, a⟩ ⟨a', y'⟩
    have e1 : ∀ z, X.adjoinWireCoord E false 0 ((X.cellWireCoord R E false).symm z) = (z, ()) := fun z =>
      (X.adjoinWireCoord E false 0).apply_symm_apply ((Equiv.prodPUnit (Fin qP)).symm z)
    show successiveCarrierPassage ((chargedSel period V W (Charged.chargeOf period
        (Charged.dletter period false (ExpansionTable.pairDegV period false)))).pass t)
        ((FrobCodeFamily.Carrier.unitC F).pass t)
        ((X.adjoinWireCoord E false 0) ((X.cellWireCoord R E false).symm y), a)
        (a', (X.adjoinWireCoord E false 0) ((X.cellWireCoord R E false).symm y')) =
      successiveCarrierPassage ((W (1 : ZMod period).val).pass t) ((FrobCodeFamily.Carrier.unitC F).pass t)
        ((y, ()), a) (a', (y', ()))
    rw [e1, e1, hc]
  · have hc : chargedSel period V W (Charged.chargeOf period
        (Charged.dletter period false (-ExpansionTable.pairDegV period false))) = W (-1 : ZMod period).val := by
      rw [Charged.chargeOf_dletter]
      show chargedSel period V W (Charged.letter period false (-(1 : ZMod period))) = _
      unfold chargedSel
      rw [Charged.letterEquiv_letter]
      rfl
    ext ⟨y, a⟩ ⟨a', y'⟩
    have e1 : ∀ z, X.adjoinWireCoord E false 1 ((X.cellWireCoord R E true).symm z) = (z, ()) := fun z =>
      (X.adjoinWireCoord E false 1).apply_symm_apply ((Equiv.prodPUnit (Fin qP)).symm z)
    show successiveCarrierPassage ((chargedSel period V W (Charged.chargeOf period
        (X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false))))).pass t)
        ((FrobCodeFamily.Carrier.unitC F).pass t)
        ((X.adjoinWireCoord E false 1) ((X.cellWireCoord R E true).symm y), a)
        (a', (X.adjoinWireCoord E false 1) ((X.cellWireCoord R E true).symm y')) =
      successiveCarrierPassage ((W (-1 : ZMod period).val).pass t) ((FrobCodeFamily.Carrier.unitC F).pass t)
        ((y, ()), a) (a', (y', ()))
    rw [e1, e1, X.dual_wireLetter false, hc]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
