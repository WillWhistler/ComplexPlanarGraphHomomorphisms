module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceMates
public import SymPlGH.Evaluation.Odd.Record.BendWireSnakePairings
public import SymPlGH.Evaluation.Odd.Record.ActionMirrorsSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePairScalars
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carried pairings of the slot pieces at the host of the cell are one self-pairing (Section 15)

Theorem 15.20 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

At the host of the cell every letter other than the wire letters is read on `[Wᵛ, W]`, so every piece is on the side
`true` (`CellBentData.side_eq_true`), and the carried pairing of the pair words of a slot piece and of its genuine dual
piece is the nested pairing of `[Wᵛ, W]`, the pairing of `Wᵛ` around the pairing of `W`
(`CellBentData.matePairing_heq`). So the mirror laws of the turned actions follow from the mirror laws on the side
`true` for that pairing (`CellBentData.turnedMirrors_of_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "PWa" a:max => (⟨[RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
  RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]⟩ : RecordDatum.WordCat (lawsb))

set_option hygiene false in
local notation "snakeW" => RecordDatum.adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)

set_option hygiene false in
local notation "SW" => RecordDatum.fusedSelfPairing (laws := X.bendWireDatum_laws (Eb) false)
  RecordDatum.wireDual (X.bendWirePairD R' (Eb) (snakeW)) (X.bendWirePairW R' (Eb) (snakeW)) true

set_option hygiene false in
local notation "SWk" => kapp% (@id (ExactPairing (PWc true) (PWc true)))
  (kapp% (@RecordDatum.fusedSelfPairing _ _ (X.bendWireDatum_laws (Eb) false))
    (@RecordDatum.wireDual _ (X.fusedDatum (Eb))) (kapp% (X.bendWirePairD R' (Eb)) (snakeW))
    (kapp% (X.bendWirePairW R' (Eb)) (snakeW)) true)

/-- **Every letter of a slot piece at the host of the cell is read on `[Wᵛ, W]`.** -/
theorem CellBentData.fl_baseW (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    I.fl.fl (baseW a) = [RecordDatum.wireDual, RecordDatum.wire] :=
  X.wireFl_eq_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb _)

/-- **Every slot piece at the host of the cell is on the side `true`.** -/
theorem CellBentData.side_eq_true (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    I.fl.side dW (base := baseW) a = true :=
  RecordDatum.RecordVacua.FusedLetters.side_eq_true_of_fl I.fl dW a (I.fl_baseW a)

set_option maxHeartbeats 4000000 in
/-- **The carried pairing of a slot piece and of its genuine dual piece at the host of the cell is the nested pairing
of `[Wᵛ, W]`** (Section 15): the pairing of `Wᵛ` around the pairing of `W`. -/
theorem CellBentData.matePairing_heq (I : CellBentData Y Np R' X E) (b : Fin (Ib).datum.letters)
    (j : Fin ((Ib).datum.readerCount b))
    (Pr : ExactPairing (PWa ((Ib).datum.smPieceAt b (some j))) (PWa ((Ib).datum.smMateAt b j)))
    (hPr : MatePairingAt Np R' X E I.fl (hflW) b j Pr) : HEq Pr (SW) := by
  have hfl : ∀ a : Fin (Ib).datum.slotMatePieces, I.fl.fl (baseW a) = [(Rb).dual dW, dW] ∨
      I.fl.fl (baseW a) = [dW, (Rb).dual dW] := fun a =>
    X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a))
  have p := RecordDatum.RecordVacua.FusedLetters.fl_side (F := I.fl) (base := baseW) (d := dW) hfl
    ((Ib).datum.smPieceAt b (some j))
  have p' := RecordDatum.RecordVacua.FusedLetters.fl_side (F := I.fl) (base := baseW) (d := dW) hfl
    ((Ib).datum.smMateAt b j)
  have h0 := X.bendWireCarried_heq R' (Eb) (snakeW) I.hU.2 I.hUL
    (X.obimod_fusedSourceIso R' (Eb) (X.adjoinWireDatum_laws (Eb) false) I.hper I.h₁ I.h₂ I.hUL)
    (baseW ((Ib).datum.smPieceAt b (some j))) (baseW ((Ib).datum.smMateAt b j))
    (RecordDatum.adjoinWire_dual_smBase_pieceAt (W := Wb) b j) (I.fl_baseW _) (I.fl_baseW _) p p'
  have h1 := hPr.1
  kernel_exact kapp% h0 Pr h1

set_option maxHeartbeats 2000000 in
/-- **The mirror laws of the turned actions at the host of the cell from the mirror laws on the side `true` for the
nested pairing of `[Wᵛ, W]`** (Section 15). -/
theorem CellBentData.turnedMirrors_of_self (I : CellBentData Y Np R' X E)
    (hself : ∀ (v : I.cw.vacua.V) (i : I.cw.vacua.ι v),
      (letI : ExactPairing (PWc true) (PWc true) := SWk; letI : HasRightDual (PWc true) := ⟨PWc true⟩;
        I.turnedTL v true i = (RecordDatum.wordDagger (lawsb)).adjoint ((I.turnedTR v true i)ᘁ)) ∧
      (letI : ExactPairing (PWc true) (PWc true) := SWk; letI : HasRightDual (PWc true) := ⟨PWc true⟩;
        I.turnedTR v true i = (RecordDatum.wordDagger (lawsb)).adjoint ((I.turnedTL v true i)ᘁ))) :
    I.TurnedMirrors := by
  kernel_exact kapp% (@actionMirrors_of_self _ _ _ _ _ _ _ _ _ _ _ Np _ _ R' X E) I.cw I.fl
    (fun a : Fin (Ib).datum.slotMatePieces =>
      X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    I.turnedTL I.turnedTR I.side_eq_true SWk I.matePairing_heq hself

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
