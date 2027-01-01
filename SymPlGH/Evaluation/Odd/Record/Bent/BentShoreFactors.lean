module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceConjOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidPins
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The factors of a slot piece at its shore in the coordinates of the pair (Lemma 15.17)

See Lemma 15.17.

The first block, the column coordinates and the factors of a slot piece at the shore of its letter
(`bent_first_block`, `bent_column_coord`, `RNatCell.CellBentData.factors_at_shore`).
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

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Rb_2 Notation.lawsb_2

set_option hygiene false in
local notation "dW" => (show Fin (Rb).letters from RecordDatum.wireDual (R := X.fusedDatum (Eb)))

set_option hygiene false in
local notation "baseW" =>
  (show Fin (Ib).datum.slotMatePieces → Fin (Rb).letters from RecordDatum.wemb ∘ (Ib).datum.smBase)

variable {Y Np R' X E}

set_option hygiene false in
local notation "Y₁" => WordIdx (Rb).letterDim [dW]
set_option hygiene false in
local notation "Y₂" => WordIdx (Rb).letterDim [(Rb).dual dW]
set_option hygiene false in
local notation "AC" => (X.adjoinWireLetterCarrier R' E false dW).ofEquiv (Equiv.prodPUnit _)

set_option maxHeartbeats 1200000 in
/-- The first block of the bent slot piece in the coordinates of the pair. -/
theorem bent_first_block (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))) (E : X.ExtendedReaders)
    (t : Bool ⊕ N.τ) (b m : (N.family.code t).H) :
    (show Matrix (Fin q × Unit) (Fin q × Unit) ℂ from passageBlock ((AC).pass t) b m) =
      (passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t) b m).submatrix
        (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
  have hc : (X.cellWireCarrier R' E true).pass t = (pairFirstCarrier period N.V' N.W' 0).pass t := by
    rw [X.cellWireCarrier_pass_eq R' E true t]
    change (N.W' (-1 : ZMod period).val).pass t = (chargedSel period N.V' N.W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass t
    rw [Charged.chargeOf_dletter]
    change _ = (chargedSel period N.V' N.W' (Charged.letter period false (-1 : ZMod period))).pass t
    unfold chargedSel
    rw [Charged.letterEquiv_letter]
    rfl
  rw [← hc]
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  rfl

set_option maxHeartbeats 1200000 in
/-- The factors of a slot piece at its shore, in the coordinates of the pair, for period above `2`. -/
theorem CellBentData.factors_at_shore (I : CellBentData Y Np R' X E) (hper : 2 < period)
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
    (e : (Y₁ × Y₂) ≃ (Fin q × (Fin q × Unit))) (he : ∀ i j, e (i,j) = (i.1,j)) :
    I.cellPieceA ((Ib).datum.smPieceAt b (some j)) ⊗ₖ I.cellPieceB ((Ib).datum.smPieceAt b (some j)) =
      (if (show Fin 2 from b) = 0 then (1 : Matrix _ _ ℂ) else pairOneSrc (period := period) D).submatrix e e := by
  unfold cellPieceA cellPieceB
  rw [RecordDatum.smBase_pieceAt]
  generalize (show Fin 2 from b) = c
  fin_cases c
  · simp only [Fin.zero_eta, ite_true, Matrix.submatrix_one_equiv]
    exact Matrix.one_kronecker_one
  · rw [ite_eq_right (by decide)]
    obtain ⟨hg1,hg2⟩ := keptGrade_dletter_true (period := period) hper
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.submatrix_apply, he, he]
    change X.L.complexEmbedding ((X.adjoinWireDatum E false).conj (I.UL i.1 j.1)) *
        X.L.complexEmbedding (I.UL a.1 b.1) =
      srcMat D _ i.1 j.1 * (srcMat D _ a.1 b.1 * (1 : Matrix Unit Unit ℂ) a.2 b.2)
    rw [(X.adjoinWireDatum_laws E false).conj_embedding]
    erw [I.hUL i.1 j.1, I.hUL a.1 b.1]
    unfold srcMat
    erw [ite_eq_right hg1, ite_eq_left hg2, show (1 : Matrix Unit Unit ℂ) a.2 b.2 = 1 from Matrix.one_apply_eq (), mul_one]
    rfl

end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
