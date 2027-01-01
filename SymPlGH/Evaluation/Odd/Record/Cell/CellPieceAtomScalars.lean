module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSideAtom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositions
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned block actions on the live slot pieces of the cell at an atom (Lemma 15.17)

Lemmas 15.16 and 15.17.

Every slot piece of the host of the cell is read on `[Wᵛ, W]`, so it is on the side `true`
(`RNatCell.CellBentData.fl_baseW`). Its reading is `1 ⊗ U` at the unit with `U E_g = (A ⊗ B)` reindexed
(`RNatCell.CellBentData.cellPiece_hV`). With the chart of the piece cut by a central `c₀`:
- if the cut unit of block `k` acts on the copy `L_(c₀) ⊗ A` by the scalar `s`, the left turned action of the block on
  the piece is `s` times its chart (`RNatCell.CellBentData.pieceTurnedTL_atom`);
- if the right turned action of the cut unit on `Wᵛ` is `ξ R_γ ⊗ 1`, the passage of `Wᵛ` carries the copy of `c₀` to the
  copy of a central `z'` and `z' γ = t z'`, the right turned action of the block is `ξ t` times the chart
  (`RNatCell.CellBentData.pieceTurnedTR_atom`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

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
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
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

set_option hygiene false in
local notation "cPA" a:max => (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
  I.cellPieceA a)

set_option hygiene false in
local notation "cPB" a:max => (show Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
  (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ from I.cellPieceB a)

open scoped Notation.PckU_YPa_2 Notation.AtI_2 SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc


/-- The coordinates of the reader of a piece, split along the wire word. -/
private theorem unitValC_rdW_split (a : Fin (Ib).datum.slotMatePieces) :
    (Rb).unitValC (lawsb) (rdW a) =
      (((Rb).unitValC (lawsb) (rdW a)).submatrix
        (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)).symm
        (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)).symm).submatrix
        (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a))
        (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)) := by
  ext x y
  exact congrArg₂ (fun i j => (Rb).unitValC (lawsb) (rdW a) i j) (Equiv.symm_apply_apply _ x).symm
    (Equiv.symm_apply_apply _ y).symm

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
