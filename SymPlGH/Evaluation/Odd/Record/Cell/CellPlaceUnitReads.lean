module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositionsOf
public import SymPlGH.Evaluation.Odd.Record.UnitPlaceVectors
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The position vectors at the slot pieces of the cell are the place indicators of the unit (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is the opened projection of the place
of the slot; the diagonal read at the common reference: `κ(j_i ⊗ x) = x p_i`).

A live slot piece sits at the place of its slot, so the reading of a block on the piece is the identity when the point
of the block is the place of the piece and zero otherwise. The position vectors are the place indicators of the unit
of the code (`placeUnitVec`): when the codes are on their whole spaces they satisfy the laws of the position vectors
(`CellBentData.positionVectorLaws_placeUnitVec`), and the readings of the blocks through them are the readings
`[τ k = pos a]` of the blocks of the vacuum on the piece (`CellBentData.placeReads_placeUnitVec`).
-/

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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "MCPk" => (show Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCTk" T:max => (show Matrix (Fin k' × YPa a) (Fin k' × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T))

set_option maxHeartbeats 6400000 in
/-- The right multiplication by the unit of a resolved frame is the identity. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.resolvedFrame_rightMulM_unit {Γ : Type} [Group Γ] [Fintype Γ]
    [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k) : rightMulM Fr.mul Fr.unit = 1 := by
  ext i a
  simp only [rightMulM, Matrix.of_apply, Matrix.one_apply]
  rw [← Fr.mul_unit i a]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

set_option maxHeartbeats 6400000 in
/-- **The laws of the position vectors from the place indicators of the unit** (Lemma 15.17): for codes
on their whole spaces, the place indicators of the unit at any places, sorts and slots of the pieces. -/
theorem CellBentData.positionVectorLaws_placeUnitVec (I : CellBentData Y Np R' X E)
    (hP : ∀ s, (N.family.code s).P = 1) (sJ : Fin (Ib).datum.slotMatePieces → Bool ⊕ N.τ)
    (i : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))) {κ : Type} [Fintype κ] (pos : Fin (Ib).datum.slotMatePieces → κ) :
    I.PositionVectorLaws sJ i (placeUnitVec N.family sJ pos) (placeUnitVec N.family sJ pos) := by
  have hS : ∀ t, R'.toSlotFrame.unit t ∈ X.L.complexEmbedding.range :=
    fun t => ⟨X.base.unit t, (X.unitVecC_eq t).symm⟩
  have h := placeUnitVec_laws R' hP sJ pos i (frobPairCarrier period N.V' N.W' 0) X.L.complexEmbedding.range hS
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨hP, h2, h3, h4, h5, h6, h7, h2, h3, h4, h5, h6, h7⟩

open Classical in
theorem _root_.SymPlGH.Evaluation.Odd.Record.placeUnitVec_readPair {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily σ}
    {C : F.Coords} {n : ℕ} (R : C.FrameResolution n)
    {A κ ι Z : Type} [Fintype Z] [DecidableEq Z]
    (s : A → σ) (pos : A → κ) (i : ∀ a, Fin (Fintype.card (C.X (s a)))) (a : A)
    (M : Matrix (Fin n × Z) (Fin n × Z) ℂ)
    (L D : ι → Matrix (Fin n × Z) (Fin n × Z) ℂ)
    (h : (∃ τ : ι ≃ κ, ∀ j, L j = (if τ j = pos a then (1 : ℂ) else 0) • M) ∧
         (∃ τ : ι ≃ κ, ∀ j, D j = (if τ j = pos a then (1 : ℂ) else 0) • M)) :
    (∃ τ : ι ≃ κ, ∀ j, L j = (rightMulM R.toSlotFrame.mul
        (codeImage R (s a) (i a) (placeUnitVec F s pos a (τ j))) ⊗ₖ (1 : Matrix Z Z ℂ)) * M) ∧
    (∃ τ : ι ≃ κ, ∀ j, D j = (rightMulM R.toSlotFrame.mul
        (codeImage R (s a) (i a) (placeUnitVec F s pos a (τ j))) ⊗ₖ (1 : Matrix Z Z ℂ)) * M) := by
  have hm (c : κ) :
      (rightMulM R.toSlotFrame.mul (codeImage R (s a) (i a) (placeUnitVec F s pos a c)) ⊗ₖ
        (1 : Matrix Z Z ℂ)) * M = (if c = pos a then (1 : ℂ) else 0) • M := by
    rw [codeImage_placeUnitVec]
    split_ifs
    · rw [resolvedFrame_rightMulM_unit, Matrix.one_kronecker_one, Matrix.one_mul, one_smul]
    · have zero : rightMulM R.toSlotFrame.mul (0 : Fin n → ℂ) = 0 := by
        ext x y
        simp [rightMulM]
      rw [zero, Matrix.zero_kronecker, Matrix.zero_mul, zero_smul]
  obtain ⟨⟨τL, hL⟩, ⟨τR, hR⟩⟩ := h
  exact ⟨⟨τL, fun j => (hL j).trans (hm (τL j)).symm⟩, ⟨τR, fun j => (hR j).trans (hm (τR j)).symm⟩⟩

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
