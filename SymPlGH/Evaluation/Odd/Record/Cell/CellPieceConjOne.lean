module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceConjZero
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAtomSlots
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceFactorWordMoves
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The matrix of a piece of the second fused letter (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the second fused letter the matrix of a selected piece is the source identification `Ū ⊗ U` of the fused letter
with the wire word, `U` the normalised source of the cell. The grades of the two letters of the pair of the second fused
letter are `N − 1` and `1`, so their unitaries are `Ū` and `U`, and the matrix of the piece is the unitary of that pair
read on the coordinates of the fused letter (`RNatCell.wirePieceU_one_apply`; renumbered to the side `true`,
`RNatCell.pieceSel_one`). The coordinates of a slot piece of that letter are those coordinates
(`RNatCell.slotWordEquiv_fusedSource_one`). An atom of a letter algebra on the letters `wemb` passes each of them
(`RecordDatum.LetterAlgebra.IsAtom.slotComm_single`), as the cut `c₀` needs.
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

namespace RecordDatum.LetterAlgebra

end RecordDatum.LetterAlgebra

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


/-- The grade of `l(R, 1)` is not `1` above period `2`, and that of `l(R, −1)` is `1`. -/
theorem keptGrade_dletter_true (hper : 2 < period) :
    (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
        (Charged.isKeptD_one period true)).1 ≠ 1 % period ∧
      (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
        (Charged.isKeptD_negOne period true)).1 = 1 % period := by
  have h1 : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)).1 = ((-1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_one]
  have h2 : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)).1 = ((1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_negOne, neg_neg]
  refine ⟨?_, h2.trans (ZMod.val_one_eq_one_mod period)⟩
  rw [h1, Nat.mod_eq_of_lt (lt_trans one_lt_two hper)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne period)
  rw [ZMod.val_neg_one]
  omega

/-- **The matrix of a piece of the second fused letter is the unitary of its pair** (Lemmas 15.16 and 15.17):
`Ū ⊗ U` on the coordinates of the fused letter, for a reading `UL` of the normalised source `U`. -/
theorem wirePieceU_one_apply (UL : Matrix (Fin q) (Fin q) X.L.K)
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j) (hper : 2 < period)
    (x : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
    (y : WordIdx (X.adjoinWireDatum E false).letterDim
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)]) :
    X.wirePieceU R' E UL 1 x y =
      pairOneSrc (period := period) D (X.wireWordEquiv R' E x) (X.fusedSourceEquiv R' E y) := by
  obtain ⟨hg1, hg2⟩ := keptGrade_dletter_true (period := period) hper
  change X.L.complexEmbedding (UL.map (X.adjoinWireDatum E false).conj x.1 (X.fusedCoord E 1 y.1).1 *
      UL x.2.1 (X.fusedCoord E 1 y.1).2.1) =
    srcMat D _ x.1 (X.fusedCoord E 1 y.1).1 * (srcMat D _ x.2.1 (X.fusedCoord E 1 y.1).2.1 *
      (1 : Matrix Unit Unit ℂ) x.2.2 (X.fusedCoord E 1 y.1).2.2)
  have h1 : X.L.complexEmbedding (UL.map (X.adjoinWireDatum E false).conj x.1
      (X.fusedCoord E 1 y.1).1) = starRingEnd ℂ (OddSupportPair.ShoreMatrices.srcU D x.1 (X.fusedCoord E 1 y.1).1) :=
    ((X.adjoinWireDatum_laws E false).conj_embedding (UL x.1 (X.fusedCoord E 1 y.1).1)).trans
      (congrArg (starRingEnd ℂ) (hUL _ _))
  have h2 : X.L.complexEmbedding (UL x.2.1 (X.fusedCoord E 1 y.1).2.1) =
      OddSupportPair.ShoreMatrices.srcU D x.2.1 (X.fusedCoord E 1 y.1).2.1 := hUL _ _
  rw [map_mul, h1, h2]
  unfold srcMat
  have hu : (1 : Matrix Unit Unit ℂ) x.2.2 (X.fusedCoord E 1 y.1).2.2 = 1 := Matrix.one_apply_eq ()
  rw [ite_eq_right hg1, ite_eq_left hg2, hu, mul_one]
  rfl

/-- **The coordinates of a slot piece of the second fused letter are those of the source identification.** -/
theorem slotWordEquiv_fusedSource_one (a : Fin (Ib).datum.slotMatePieces)
    (i : Fin (max 1 ((Ib).datum.readerCount (show Fin (Ib).datum.letters from (1 : Fin 2)))))
    (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl ⟨show Fin (Ib).datum.letters from (1 : Fin 2), i⟩)
    (y : WordIdx (Rb).letterDim [RecordDatum.wemb ((Ib).datum.smBase a)]) :
    RecordDatum.slotWordEquiv (Wb) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) 1) y =
      (show WordIdx X.base.letterDim (X.pairOf 1) from X.fusedSourceEquiv R' E
        (cast (congrArg (fun b => WordIdx (Rb).letterDim [RecordDatum.wemb b]) (RecordDatum.smBase_eq_of_slot hp))
          y)) :=
  rfl

/-- `RNatCell.wirePieceU_one_apply` at a letter equal to the second one. -/
theorem wirePieceU_one_cast (UL : Matrix (Fin q) (Fin q) X.L.K)
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j) (hper : 2 < period)
    (b : Fin 2) (hb : b = 1)
    (x : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual, RecordDatum.wire])
    (y : WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) b]) :
    X.wirePieceU R' E UL b x y = pairOneSrc (period := period) D (X.wireWordEquiv R' E x)
      (X.fusedSourceEquiv R' E (cast (congrArg (fun b => WordIdx (X.adjoinWireDatum E false).letterDim
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) b]) hb) y)) := by
  subst hb
  exact wirePieceU_one_apply UL hUL hper x y

set_option hygiene false in
local notation "PWs" b:max => WordIdx (Rb).letterDim [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]

open scoped Notation.csd

set_option hygiene false in
local notation "hpT" => (congrArg (fun b => [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]) hs).symm.trans
  hpw

set_option hygiene false in
local notation "fSE" => ((Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim [RecordDatum.wemb b])
  (RecordDatum.smBase_eq_of_slot hp))).trans (X.fusedSourceEquiv R' E))

/-- **The matrix of a piece at the second fused letter is the unitary of its pair** (Lemmas 15.16 and 15.17): if the
matrix `P` of a slot piece of the second fused letter on the pair word of a side `s = true` is the coordinate matrix of
the reading of the fused letter on the wire word for a reading `UL` of the normalised source, then, renumbered to the
side `true`, its entries are those of the unitary of the pair of the second fused letter on the wire coordinates and the
source coordinates `e`, and the coordinates of the slot piece are `e`. -/
theorem pieceSel_one (UL : Matrix (Fin q) (Fin q) X.L.K)
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j) (hper : 2 < period)
    (a : Fin (Ib).datum.slotMatePieces)
    (i : Fin (max 1 ((Ib).datum.readerCount (show Fin (Ib).datum.letters from (1 : Fin 2)))))
    (hp : (Ib).datum.slotMateEquiv.symm a = Sum.inl ⟨show Fin (Ib).datum.letters from (1 : Fin 2), i⟩)
    {s : Bool} (hs : s = true)
    (hpw : [RecordDatum.fusedX (Rb) dW s, RecordDatum.fusedY (Rb) dW s] = [RecordDatum.wireDual, RecordDatum.wire])
    (Pm : Matrix (PWs s) (WordIdx (Rb).letterDim [RecordDatum.wemb ((Ib).datum.smBase a)]) ℂ)
    (hP : Pm = (X.wirePieceU R' E UL ((Ib).datum.smBase a)).submatrix
      (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hpw)) id) :
    (∀ (x : PWs true) u, Pm.submatrix (csd).symm id x u =
      pairOneSrc (period := period) D
        (X.wireWordEquiv R' E (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (hpT)) x)) ((fSE) u)) ∧
    ∀ u, RecordDatum.slotWordEquiv (Wb) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) 1) u =
      (show WordIdx X.base.letterDim (X.pairOf 1) from (fSE) u) := by
  refine ⟨fun x u => ?_, fun u => slotWordEquiv_fusedSource_one a i hp u⟩
  subst hs
  subst hP
  kernel_exact wirePieceU_one_cast UL hUL hper _ (RecordDatum.smBase_eq_of_slot hp) x u

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
