module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceOrbitReading
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaderLetter
public import SymPlGH.Evaluation.Odd.Record.OneKronUnitary
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The matrix of a selected piece is unitary (Lemma 15.17)

See Lemma 15.17.

The map of a selected piece to its pair word is read as `1 ⊗ U` (`RNatCell.CellBentData.unitValC_pieceφ`), and its
reading is an isometry and a coisometry (`pieceφ_iso`, `FusedLetters.pieceφ_coiso`), so `U` is unitary
(`RNatCell.CellBentData.pieceU_isometry`, `RNatCell.CellBentData.pieceU_unitary`).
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

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reference of a lawful datum has a coordinate**: its reading at the unit is `1`. -/
theorem reg_pos_of_laws (laws : R.Laws) : 0 < R.rdim := by
  rcases Nat.eq_zero_or_pos R.rdim with h | h
  · have e := laws.reading_unit
    have : (∑ i : R.Reg, R.reading i * R.unit i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact absurd i.isLt (by omega)
    rw [this] at e
    exact absurd e zero_ne_one
  · exact h

end RecordDatum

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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2

include Np in
/-- **The matrix of a selected piece is an isometry**: `U† U = 1`. -/
theorem CellBentData.pieceU_isometry (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    (I.pieceU a)ᴴ * I.pieceU a = 1 := by
  have r : (Rb).Reg := ⟨0, RecordDatum.reg_pos_of_laws (lawsb)⟩
  have hu := I.unitValC_pieceφ a
  have hi := RecordDatum.RecordVacua.FusedLetters.pieceφ_iso (F := I.fl) (d := dW) (base := baseW) hflW a
  exact app_unchecked% @RecordDatum.isometry_of_unitValC_one_kron (Ib).L (Rb) (lawsb) [baseW a]
    [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
      RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]
    (I.fl.pieceφ dW (base := baseW) hflW a) hi (I.pieceU a) hu r

include Np in
/-- **The matrix of a selected piece is unitary**: `U U† = 1`. -/
theorem CellBentData.pieceU_unitary (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    I.pieceU a * (I.pieceU a)ᴴ = 1 := by
  have r : (Rb).Reg := ⟨0, RecordDatum.reg_pos_of_laws (lawsb)⟩
  have hu := I.unitValC_pieceφ a
  have hi := RecordDatum.RecordVacua.FusedLetters.pieceφ_coiso (F := I.fl) (d := dW) (base := baseW) hflW a
  exact app_unchecked% @RecordDatum.coisometry_of_unitValC_one_kron (Ib).L (Rb) (lawsb) [baseW a]
    [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
      RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]
    (I.fl.pieceφ dW (base := baseW) hflW a) hi (I.pieceU a) hu r

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
