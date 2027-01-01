module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedPinCutsWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairWordBridge
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceReads
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The conjugate by the matrix of a piece of the first fused letter (Lemma 15.17)

Lemma 15.17.

At the first fused letter the matrix of a selected piece is the permutation matrix of the matching of the coordinates
of the fused letter with those of the wire word (`fusedWireEquiv`), and the coordinates of a slot piece of that letter
are those of its pair word along the same matching. So the conjugate by the matrix of the piece of a matrix of the pair
word read on the coordinates of the piece is that matrix read on the wire word (`RNatCell.CellBentData.pieceConj_zero`).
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
  Notation.baseW_2 Notation.rdW Notation.hflW

local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

open scoped Notation.CBaseY

/-- The coordinate matrix of the reading of the first fused letter on the wire word is the permutation matrix of the
matching of coordinates. -/
theorem wirePieceU_zero_apply (UL : Matrix (Fin q) (Fin q) X.L.K) (b : Fin 2) (hb : b = 0)
    (x : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
    (y : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) b]) :
    X.wirePieceU R' E UL b x y = if x = X.fusedWireEquiv E
      (cast (congrArg (fun b => WordIdx (X.adjoinWireDatum E false).letterDim
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) b]) hb) y) then 1 else 0 := by
  subst hb
  simp only [ResolvedChargedData.wirePieceU, Fin.cases_zero, Matrix.map_apply, Matrix.of_apply, cast_eq]
  split_ifs <;> simp

/-- **The coordinates of a slot piece of the first fused letter, matched with the wire word, are those of its pair
word.** -/
theorem slotWordEquiv_fusedWire_zero (a : Fin (Ib).datum.slotMatePieces)
    (i : Fin (max 1 ((Ib).datum.readerCount (show Fin (Ib).datum.letters from (0 : Fin 2)))))
    (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl ⟨show Fin (Ib).datum.letters from (0 : Fin 2), i⟩)
    (w : WordIdx (Rb).letterDim [RecordDatum.wireDual, RecordDatum.wire]) :
    RecordDatum.slotWordEquiv (Wb) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) 0)
        (((Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim [RecordDatum.wemb b])
          (RecordDatum.smBase_eq_of_slot hp))).trans (X.fusedWireEquiv E)).symm w) =
      (show WordIdx X.base.letterDim (X.pairOf 0) from w) := by
  simp only [RecordDatum.slotWordEquiv, ResolvedChargedData.fusedWireEquiv]
  exact (Equiv.symm_apply_apply _ _)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
