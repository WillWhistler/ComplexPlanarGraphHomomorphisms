module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentShoreFactors
public import SymPlGH.Evaluation.Odd.Record.ForwardAtShore
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The forward comparison at a slot piece from the plain comparison on the pair (Lemma 15.17)

See Lemma 15.17.

The plain comparison of the passed second-leg action of the centre with the comparison slices on the pair gives
the forward comparison read through the factors of a slot piece (`RNatCell.CellBentData.forward_of_plain_at_slot`).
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

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The forward comparison at a slot piece from the plain comparison on the pair: the passage blocks of the adjoined
wire letter, tensored with `M`, intertwine the cell pieces with the combination of the split place slices. -/
theorem CellBentData.forward_of_plain_at_slot (I : CellBentData Y Np R' X E)
    (hper : 2 < period) (G : pair.ShoreMatrices C finite S.charts)
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
    (e : (Y₁ × Y₂) ≃ (Fin q × (Fin q × Unit))) (he : ∀ i j, e (i,j) = (i.1,j))
    {J : Type} [Fintype J] (t : Bool ⊕ N.τ)
    (p : Matrix (Fin q × (Fin q × Unit)) (J × (Fin q × (Fin q × Unit))) ℂ)
    (p₀ : J → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (f : Matrix J (N.family.code t).H ℂ)
    (M : (N.family.code t).H → Matrix (Fin q × Unit) (Fin q × Unit) ℂ)
    (hplain : ∀ m, (∑ z, passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t) z m ⊗ₖ M z) =
      ∑ c, f c m • p₀ c)
    (hp : ∀ c, placeSlice p c = if (show Fin 2 from b) = 0 then p₀ c
        else (pairOneSrc (period := period) D)ᴴ * p₀ c * pairOneSrc (period := period) D) :
    let U := I.cellPieceA ((Ib).datum.smPieceAt b (some j)) ⊗ₖ I.cellPieceB ((Ib).datum.smPieceAt b (some j))
    ∀ m, (∑ z, passageBlock ((AC).pass t) z m ⊗ₖ (show Matrix Y₂ Y₂ ℂ from M z)) * U =
      U * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p e) c) := by
  intro U
  let P₁ := if (show Fin 2 from b) = 0 then (1 : Matrix _ _ ℂ) else pairOneSrc (period := period) D
  have hP : P₁ * P₁ᴴ = 1 := by
    unfold P₁
    split
    · rw [Matrix.conjTranspose_one, Matrix.one_mul]
    · exact pairOneSrc_unitary G
  have hs : ∀ c, placeSlice p c = P₁ᴴ * p₀ c * P₁ := by
    intro c
    rw [hp]
    unfold P₁
    split
    · rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · rfl
  kernel_exact forward_at_shore e (fun i => i.1) (fun j => j) he
    (passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t)) M (passageBlock ((AC).pass t))
    (fun z => (show Matrix Y₂ Y₂ ℂ from M z)) P₁ U p p₀ f
    (bent_first_block R' X E t) (fun _ => rfl) (I.factors_at_shore hper b j e he) hP hs hplain
end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
