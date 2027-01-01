module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceRange
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of a member reader is over the field (Lemma 15.17)

See Lemma 15.17.

The copy `(L_e ⊗ (A ⊗ B)) Θ` of the reader of a slot piece at a member, and its carried image, are over the field
(`RNatCell.CellBentData.member_copy_over`).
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

/-- The right cut operator of the unit value of a bimodule map has entries over the field `L`. -/
theorem MatOverL.carried_unit {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (l : List (Fin R.letters)) {u : List (Fin R.letters)} {f : R.OMap u u} (hf : R.OBimod laws f) :
    MatOverL L (RecordDatum.rightCutOp (R.wordPassC laws l) (R.unitValC laws f)) := by
  rw [RecordDatum.rightCutOp_unitValC l hf]
  exact fun i j => ⟨_, rfl⟩

/-- The image of a matrix over the field under the carried unit value of a bimodule map is over the
field. -/
theorem MatOverL.carried_image {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (l : List (Fin R.letters)) {u : List (Fin R.letters)} {f : R.OMap u u} (hf : R.OBimod laws f)
    (B : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ)
    (hB : R.unitValC laws f = B)
    {J : Type} {V : Matrix (R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u)) J ℂ}
    (hV : MatOverL L V) :
    MatOverL L (RecordDatum.rightCutOp (R.wordPassC laws l) B * V) := by
  rw [← hB]
  exact (MatOverL.carried_unit l hf).mul hV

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

private theorem wire_factors_over (_Y : RNatCell S C finite)
    (R' : Cd.FrameResolution k') (X : ResolvedChargedData D period R'.toSlotFrame
      (R'.carrierLetters N.charged) N.letterSort (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) (U : Matrix (Fin q) (Fin q) X.L.K) (c : Fin 2) :
    MatOverL X.L (X.wirePieceA R' E U c) ∧ MatOverL X.L (X.wirePieceB R' E U c) := by
  refine Fin.cases ?_ (fun i => ?_) c
  · exact ⟨MatOverL.one, MatOverL.one⟩
  · exact ⟨fun p q => ⟨_, rfl⟩, fun p q => ⟨_, rfl⟩⟩

set_option maxHeartbeats 1200000 in
/-- The copy of the reader of a slot piece at a member, and its compressed form, have entries over
the field `L`. -/
theorem CellBentData.member_copy_over (I : CellBentData Y Np R' X E)
    (a : Fin (Ib).datum.slotMatePieces) (c : (Rb).Reg → X.L.K)
    (reader : (Rb).OMap [baseW a] [baseW a]) :
    let e := (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)).symm
    MatOverL X.L ((((Rb).leftMulC c) ⊗ₖ (I.cellPieceA a ⊗ₖ I.cellPieceB a)) *
      ((Rb).unitValC (lawsb) reader).submatrix e e) := by
  intro e
  obtain ⟨hA,hB⟩ := wire_factors_over Y R' X E I.UL ((Ib).datum.smBase a)
  have hL : MatOverL X.L ((Rb).leftMulC c) := fun i j => ⟨_, rfl⟩
  have hr : MatOverL X.L ((Rb).unitValC (lawsb) reader) := fun i j => ⟨_, rfl⟩
  kernel_exact (hL.kron (hA.kron hB)).mul (hr.submatrix e e)
end RNatCell
end HostData
end SymPlGH.Evaluation.Odd.Record
