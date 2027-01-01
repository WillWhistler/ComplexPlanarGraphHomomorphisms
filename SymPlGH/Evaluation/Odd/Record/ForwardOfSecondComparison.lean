module

public import SymPlGH.Evaluation.Odd.Record.ForwardOfPlainAtSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The forward comparison of a slot piece from the second comparison of the readers (Lemma 15.17)

See Lemma 15.17.

The second comparison carried by the readers of the comparison codes gives the forward comparison at every slot
piece, with both passing squares (`RNatCell.CellBentData.forward_of_second_comparison`).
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

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The forward comparison of a slot piece from the second comparison of the readers: a natural comparison of the pair
that is plain on the first carrier gives a natural comparison whose passage blocks intertwine the cell pieces with the
split place slices. -/
theorem CellBentData.forward_of_second_comparison (I : CellBentData Y Np R' X E)
    (hper : 2 < period) (G : pair.ShoreMatrices C finite S.charts)
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
    (e : (Y₁ × Y₂) ≃ (Fin q × (Fin q × Unit))) (he : ∀ i j, e (i,j) = (i.1,j))
    (s t : Bool ⊕ N.τ)
    (p : Matrix (Fin q × (Fin q × Unit)) ((N.family.code s).H × (Fin q × (Fin q × Unit))) ℂ)
    (M : (N.family.code t).H → Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :
    let A := frobPairCarrier period N.V' N.W' 0
    let U := I.cellPieceA ((Ib).datum.smPieceAt b (some j)) ⊗ₖ I.cellPieceB ((Ib).datum.smPieceAt b (some j))
    (∃ (f : Matrix (N.family.code s).H (N.family.code t).H ℂ)
       (p₀ : (N.family.code s).H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ),
      MatrixPassNatural (A.pass t) (A.pass s) f ∧
      (∀ u, MatrixPassNatural (N.family.T t u) (N.family.T s u) f) ∧
      (∀ m, (∑ z, passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t) z m ⊗ₖ M z) =
        ∑ c, f c m • p₀ c) ∧
      (∀ c, placeSlice p c = if (show Fin 2 from b) = 0 then p₀ c else
        (pairOneSrc (period := period) D)ᴴ * p₀ c * pairOneSrc (period := period) D)) →
    ∃ f : Matrix (N.family.code s).H (N.family.code t).H ℂ,
      MatrixPassNatural (A.pass t) (A.pass s) f ∧
      (∀ u, MatrixPassNatural (N.family.T t u) (N.family.T s u) f) ∧
      ∀ m, (∑ z, passageBlock ((AC).pass t) z m ⊗ₖ (show Matrix Y₂ Y₂ ℂ from M z)) * U =
        U * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p e) c) := by
  intro A U h
  obtain ⟨f,p₀,hf0,hf,hplain,hp⟩ := h
  exact ⟨f,hf0,hf,I.forward_of_plain_at_slot hper G b j e he t p p₀ f M hplain hp⟩

end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
