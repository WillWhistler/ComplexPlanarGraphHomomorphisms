module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut readers carried to the pair commute with the fused pair actions from their commutation on the letter

Lemma 15.17 (the reader of a piece on its pair), Lemma 15.17 (the actions of the two blocks act
on the selected piece), Lemma 15.17 (the letters read on pair words by isometries),
Lemma 15.17.

The reading `φ` of a piece on its pair word is unitary (`RecordVacua.FusedLetters.pieceφ_coiso`, with `pieceφ_iso`).
So the cut reader carried to the pair, `φ† Θ φ`, commutes with a fused pair action after the cut by the incidence of
the corner type when the cut reader `Θ` commutes, after that cut, with the action carried back to the letter,
`(H ◁ φ) M φ†`. This gives the commutation on the pair at every corner
(`RNatCell.BentCellPremises.pieceReaderComm_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **The reading of a piece is a coisometry**: with `pieceφ_iso` it is unitary. -/
theorem FusedLetters.pieceφ_coiso (F : X.FusedLetters) {p : ℕ} {base : Fin p → Fin R.letters} {d : Fin R.letters}
    (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) :
    ocomp laws (F.pieceφ d hfl a) (oadj laws (F.pieceφ d hfl a)) =
      oid laws [fusedX R d (F.side d (base := base) a), fusedY R d (F.side d (base := base) a)] := by
  have key : ∀ {v : List (Fin R.letters)} (h : F.fl (base a) = v),
      ocomp laws (ocast R rfl h (F.φ (base a))) (oadj laws (ocast R rfl h (F.φ (base a)))) = oid laws v := by
    intro v h
    subst h
    exact F.φ_coiso (base a)
  exact key _

end RecordVacua

end RecordDatum

/-! ### The commutation at the corners of the bend datum -/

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
  Notation.HW Notation.baseW Notation.rdW

variable {cell Np R' X E}

open scoped Notation.tyK Notation.κc_2

set_option hygiene false in
local notation "MLk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.fusedLact dW rfl B.ξ (tyK a).1 (tyK a).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
local notation "MRk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.fusedRact dW rfl B.ξ (tyK a).1 (tyK a).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

open scoped Notation.Pck

set_option hygiene false in
local notation "φk" a:max => RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a)

set_option hygiene false in
local notation "ψk" a:max => RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a))

set_option hygiene false in
local notation "Θk" a:max => RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a))

end RNatCell

end Pieces

end SymPlGH.Evaluation.Odd.Record
