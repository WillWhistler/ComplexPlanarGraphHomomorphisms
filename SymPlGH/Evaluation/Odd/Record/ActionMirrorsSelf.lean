module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceMates
public import SymPlGH.Decision.Spaces.Pair.MirrorPairingTransport
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror laws of block actions from one self-pairing on side `true` (Section 15)

Lemma 15.23 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

`RecordVacua.FusedLetters.side_eq_true_of_fl`: a piece read on `[d, dᵛ]` is on the side `true`;
`RNatCell.actionMirrors_of_self`: **the mirror laws of block actions** (`ActionMirrors`) when every piece is read on
the pair word of side `true`, every carried pairing of a slot piece with its genuine dual piece is one pairing `S` of
that word with itself, and the block actions on side `true` are mirrors for `S` (`RecordVacua.turnedFused_mirrors`
for the self pairing).
-/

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

/-- **A piece read on `[d, dᵛ]` is on the side `true`.** -/
theorem RecordDatum.RecordVacua.FusedLetters.side_eq_true_of_fl {L' : ExactFieldPresentation}
    {R₁ : RecordDatum L'} {laws₁ : R₁.Laws} {Xv : RecordDatum.RecordVacua laws₁} (F : Xv.FusedLetters) {p : ℕ}
    {base : Fin p → Fin R₁.letters} (d : Fin R₁.letters) (a : Fin p) (h : F.fl (base a) = [d, R₁.dual d]) :
    F.side d (base := base) a = true := by
  unfold RecordDatum.RecordVacua.FusedLetters.side
  simp only [h, decide_true]

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC Notation.YP Notation.PWa Notation.PWb

variable {Cw : WireCell (lawsb)}

include Np in
/-- **The mirror laws of block actions from a self-pairing on side `true`** (Section 15): when every piece is read on
the pair word of side `true` and every carried pairing of a slot piece with its genuine dual piece is the pairing
`S`, the mirror laws for `S` on side `true` are the mirror laws of the actions. -/
theorem actionMirrors_of_self (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b)))
    (hside : ∀ a, Fl.side dW (base := baseW) a = true) (S : ExactPairing (PWb true) (PWb true))
    (hpair : ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
      (Pr : ExactPairing (PWa ((Ib).datum.smPieceAt b (some j))) (PWa ((Ib).datum.smMateAt b j))),
      MatePairingAt Np R' X E Fl hfl b j Pr → HEq Pr S)
    (hself : ∀ (v : Cw.vacua.V) (i : Cw.vacua.ι v),
      (letI := S; letI : HasRightDual (PWb true) := ⟨PWb true⟩;
        TL v true i = (wordDagger (lawsb)).adjoint ((TR v true i)ᘁ)) ∧
      (letI := S; letI : HasRightDual (PWb true) := ⟨PWb true⟩;
        TR v true i = (wordDagger (lawsb)).adjoint ((TL v true i)ᘁ))) :
    ActionMirrors Np R' X E Fl hfl TL TR := by
  intro b j Pr hPr
  have h := hpair b j Pr hPr
  refine ⟨fun v i => ?_, fun v i => ?_⟩
  · exact mirror_of_heq (wordDagger (lawsb)) (fun s => PWb s) (fun s => TL v s i) (fun s => TR v s i) (hside _)
      (hside _) Pr S h (hself v i).1
  · exact mirror_of_heq (wordDagger (lawsb)) (fun s => PWb s) (fun s => TR v s i) (fun s => TL v s i) (hside _)
      (hside _) Pr S h (hself v i).2

end RNatCell

end Pieces

end SymPlGH.Evaluation.Odd.Record
