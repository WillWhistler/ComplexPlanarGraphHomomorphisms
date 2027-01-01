module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLeftUnitor
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRightRecord
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinPieceCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinMove
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The same-pin left law of the host on the record charts (Lemma 15.17)

See Lemmas 15.17 and 13.19.

A left action `A` of a word `B` on the letter `d = Wᵛ ⊗ 𝟙` of the host, beside `dᵛ = W ⊗ 𝟙`, read on pins on the record
words `v = cellWord (d ⊗ dᵛ)`, `h = cellWord B`, `h ++ v = cellWord (B ⊗ (d ⊗ dᵛ))`, has pinned blocks `P_q` that
satisfy the same-pin law after the head cuts `P_q (∑_p K_(p q) ⊗ G_(p h)) = G_(q h) P_q`, with `K` the blocks of the
passage of `B` and `G_(p h) = F_p Mid_(p h)` the slices after the head cut, renumbered on the record words
(`RNatCell.record_sameLaw_left`): the action moved to `Wᵛ` by the unitor has the same pinned readings
(`RNatCell.pairReadAll_assocInv_cellUnitorActL`), the same-pin law after the cuts holds at the cell
(`RNatCell.pairReadAll_midTensor_samePin_cut_of_legSupport`), and `Fine.sameLaw_reindex` carries it to the record
charts. This is the form the summed left law of the factors uses (`Fine.summed_left_of_sameLaw`); it needs no landing
of the individual pieces on their own pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.MidS Notation.LfB Notation.WL_3 Notation.PosEY Notation.wT Notation.wF

set_option hygiene false in
local notation "evR" => (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hv)).trans (cellWordEquiv Y N R' X E (wT ⊗ wF))

set_option hygiene false in
local notation "ehR" => (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hh)).trans (cellWordEquiv Y N R' X E B)

set_option hygiene false in
local notation "PR" s:max => (Matrix.of fun z y => pairReadAll Y ((α_ B wT wF).inv ≫ (Ad ▷ wF)) (s, z) (s, y)).submatrix
  (cellWordEquiv Y N R' X E (wT ⊗ wF)) (cellWordEquiv Y N R' X E (B ⊗ (wT ⊗ wF)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
