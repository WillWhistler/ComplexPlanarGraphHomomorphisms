module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUUnitary
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedUnitVal
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix of a selected piece is the matrix of the wire identification of its letter (Lemma 15.17)

Lemma 15.17.

A map read at the unit as `1 ⊗ U` determines `U` (`RecordDatum.one_kron_cancel`), and a cast of the target word reads as
the cast of the matrix (`RecordDatum.unitValC_ocast_one_kron`). The map of a selected piece is the cast of the
identification `wireφ` of its letter with its pair word, so its matrix is the matrix of that identification renumbered
on the pair word of the piece (`RNatCell.CellBentData.pieceU_eq_wire`): the permutation of the coordinates of the fused
letter of the left shore with the wire word (`unitValC_fusedWireIso`), the conjugate source and the source of the right
shore (`unitValC_fusedSourceIso`), and the identity at the wire letters (`exists_unitValC_wireφ`).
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


namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A matrix beside the identity of the reference is determined**: `1 ⊗ U = 1 ⊗ U'` gives `U = U'`. -/
theorem one_kron_cancel {m n : Type} (r : R.Reg) {U U' : Matrix m n ℂ}
    (h : (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U') : U = U' := by
  ext i j
  have e := congrFun (congrFun h (r, i)) (r, j)
  simpa only [kroneckerMap_apply, Matrix.one_apply_eq, one_mul] using e

/-- **A cast of the target word reads as the cast of the matrix**: from `unitValC f = 1 ⊗ U`, the cast of `f` along
`v = v'` reads as `1 ⊗ U` renumbered on `v'`. -/
theorem unitValC_ocast_one_kron {u v v' : List (Fin R.letters)} (h : v = v') (f : R.OMap u v)
    {U : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ}
    (hf : R.unitValC laws f = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ U) :
    R.unitValC laws (ocast R rfl h f) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ
      U.submatrix (Equiv.cast (congrArg (WordIdx R.letterDim) h.symm)) id := by
  subst h
  exact hf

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

set_option maxHeartbeats 1000000 in
include Np in
/-- **The matrix of a selected piece is determined by its reading**: if the map of the piece reads as `1 ⊗ W`, then
`U = W`. -/
theorem CellBentData.pieceU_eq_of_unitValC (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces)
    {W : Matrix (WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
        RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]) (WordIdx (Rb).letterDim [baseW a]) ℂ}
    (hW : (Rb).unitValC (lawsb) (I.fl.pieceφ dW (base := baseW) hflW a) = (1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ W) :
    I.pieceU a = W := by
  have h := app_unchecked% @Eq.trans _ ((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ I.pieceU a)
    ((Rb).unitValC (lawsb) (I.fl.pieceφ dW (base := baseW) hflW a)) ((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ W)
    (I.unitValC_pieceφ a).symm hW
  exact RecordDatum.one_kron_cancel ⟨0, RecordDatum.reg_pos_of_laws (lawsb)⟩ h

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
