module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSurvivingBlockScalars
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOps
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaderCopy
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block scalars of a live slot piece of the cell from the operators of the cut units (Lemma 15.17)

Lemma 15.17 (the selected pieces carry their own readers; the diagonal read at
the common reference: `κ(j_i ⊗ x) = x p_i`, the right action of the vacuum block through the host product;
the lifted vacuum is cut in the opening by multiplication by its own lifted block unit `p̂_i`), Lemma 15.16.

The turned actions of the cut units are operators: `T_k` on `R ⊗ W` (left) and `D_k` on `R ⊗ Wᵛ` (right). The chart
of a live slot piece cut by a central `c₀` is read through the **range of its cut reader**, the copy
`(L_(c₀) ⊗ (A ⊗ B)) Θ` on `[W, Wᵛ]` (`RNatCell.cellReaderCoords` for `Θ`):
- if `T_k ⊗ 1` acts on that copy by `s`, the left turned action of the block on the piece is `s` times its chart
  (`RNatCell.CellBentData.pieceTurnedTL_copy`); if `D_k`, carried through `W`, acts on it by `s`, so does the right
  turned action (`RNatCell.CellBentData.pieceTurnedTR_copy_op`);
- if the `T_k ⊗ 1` act on the nonzero copy by scalars of the field, compose there as the blocks and sum to `1`
  there, and likewise the carried `D_k`, the blocks act on the piece as scalars forming a partition of `1` for both
  turned actions (`RNatCell.CellBentData.turnedBlockScalars_of_ops`).
The copy `L_(c₀) ⊗ (A ⊗ B)` of the whole range is not used: it does not see the refinement of the reader, and when
the vacuum splits over an old label it does not lie under one block. The operator form on it
(`RNatCell.CellBentData.pieceTurnedTR_atom_op`) is kept.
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
  Notation.baseW_2 Notation.rdW Notation.hflW Notation.PckU_YPa_2 Notation.AtI_2
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc

set_option hygiene false in
local notation "MCP" => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) PckU)

set_option hygiene false in
local notation "MCT" T:max k:max => (show Matrix ((Rb).Reg × YPa a) ((Rb).Reg × YPa a) ℂ from
  RecordDatum.wordMatChart (lawsb) (PckU ≫ T v (I.fl.side dW (base := baseW) a) k))


set_option hygiene false in
local notation "cPA" a:max => (show Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ from
  I.cellPieceA a)

set_option hygiene false in
local notation "cPB" a:max => (show Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
  (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ from I.cellPieceB a)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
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


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The coordinates of the reader of a selected piece on the wire word** `[W, Wᵛ]`, split along the coordinates of
its fused letter. -/
abbrev cellReaderCoords (a : Fin (Ib).datum.slotMatePieces) :
    Matrix ((Rb).Reg × (WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [(Rb).dual dW]))
      ((Rb).Reg × (WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [(Rb).dual dW])) ℂ :=
  ((Rb).unitValC (lawsb) (rdW a)).submatrix
    (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)).symm
    (Equiv.prodCongr (Equiv.refl (Rb).Reg) (cellPieceG (X := X) (E := E) a)).symm

set_option hygiene false in
local notation "VCa" => ((Rb).leftMulC c₀ ⊗ₖ ((cPA a) ⊗ₖ (cPB a))) * cellReaderCoords (X := X) (E := E) a

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The left turned action of a block on a live slot piece of the cell from its action on the range of the cut
reader** (Lemma 15.17): if the value `T` of the left turned action of the cut unit, extended by the identity
of `Wᵛ`, acts on the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` by the scalar `s`, the left turned action on the piece is `s` times
its chart. -/
theorem CellBentData.pieceTurnedTL_copy (I : CellBentData Y Np R' X E) {c₀ : (Rb).Reg → X.L.K}
    (hcC : (Rb).IsCentral c₀) (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V) (k : I.cw.vacua.ι v)
    (T : Matrix ((Rb).Reg × WordIdx (Rb).letterDim [dW]) ((Rb).Reg × WordIdx (Rb).letterDim [dW]) ℂ)
    (hTv : (Rb).unitValC (lawsb) (RecordDatum.stateActO (lawsb)
        (RecordDatum.ocomp (lawsb) (I.cw.vacua.Q v k) (I.cw.vacua.unit v))
        (I.cw.vacua.turnedSideR I.bp I.ξ v k I.hH)) = T)
    (s : ℂ) (hcopy : leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) T * VCa = s • VCa) :
    MCT I.turnedTL k =
      s • MCP := by
  have hK := sum_kron_matrixUnit T
  rw [hK] at hcopy
  kernel_exact kapp% (@RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_turnedL_copy X.L (Rb) (lawsb)
    I.cw.vacua (dW) I.bp I.fl)
    (Ib).datum.slotMatePieces (baseW)
    (fun a' : Fin (Ib).datum.slotMatePieces =>
      X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a')))
    a (I.fl_baseW a) I.hbp I.ξ v k I.hH (I.cw.vacua.obimod_unit v) (I.cw.vacua.obimod_Q v k) c₀ hcC (rdW a)
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a) (I.cellPieceU a) (I.unitValC_cellPieceφ a)
    (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [(Rb).dual dW])
    (inferInstance : Fintype (WordIdx (Rb).letterDim [dW])) (inferInstance : DecidableEq (WordIdx (Rb).letterDim [dW]))
    (inferInstance : Fintype (WordIdx (Rb).letterDim [(Rb).dual dW]))
    (inferInstance : DecidableEq (WordIdx (Rb).letterDim [(Rb).dual dW]))
    (cellPieceG (X := X) (E := E) a) (cellReaderCoords (X := X) (E := E) a)
    (unitValC_rdW_split a) (cPA a) (cPB a) (I.cellPiece_hV a)
    (WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [dW])
    (inferInstance : Fintype (WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [dW]))
    (fun p : WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [dW] =>
      (Matrix.of fun l l' => T (l, p.1) (l', p.2) : Matrix (Rb).Reg (Rb).Reg ℂ))
    (fun p : WordIdx (Rb).letterDim [dW] × WordIdx (Rb).letterDim [dW] =>
      (Matrix.of fun y y' => if y = p.1 ∧ y' = p.2 then (1 : ℂ) else 0 :
        Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)) (hTv.trans hK) s hcopy

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The right turned action of a block on a live slot piece of the cell from its action on the range of the cut
reader** (Lemma 15.17, the checking rule): if the value `D` of the right turned action of the cut unit on `Wᵛ`, carried
through `W`, acts on the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` by the scalar `s`, the right turned action on the piece is `s`
times its chart. -/
theorem CellBentData.pieceTurnedTR_copy_op (I : CellBentData Y Np R' X E) {c₀ : (Rb).Reg → X.L.K}
    (hcC : (Rb).IsCentral c₀) (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V) (k : I.cw.vacua.ι v)
    (D : Matrix ((Rb).Reg × WordIdx (Rb).letterDim [(Rb).dual dW])
      ((Rb).Reg × WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)
    (hUL : (Rb).unitValC (lawsb) (RecordDatum.stateActRO (lawsb)
        (RecordDatum.ocomp (lawsb) (I.cw.vacua.Q v k) (I.cw.vacua.unit v))
        (I.cw.vacua.turnedSideL I.bp I.ξ v k I.hH)) = D)
    (s : ℂ) (hcopy : RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) D * VCa = s • VCa) :
    MCT I.turnedTR k =
      s • MCP := by
  kernel_exact kapp% (@RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_turnedR_copy_op X.L (Rb) (lawsb)
    I.cw.vacua (dW) I.bp I.fl)
    (Ib).datum.slotMatePieces (baseW)
    (fun a' : Fin (Ib).datum.slotMatePieces =>
      X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a')))
    a (I.fl_baseW a) I.hbp I.ξ v k I.hH (I.cw.vacua.obimod_unit v) (I.cw.vacua.obimod_Q v k) c₀ hcC (rdW a)
    (RecordDatum.obimod_wireSmReader (W := Wb) (Ib).laws (hWb) a) (I.cellPieceU a) (I.unitValC_cellPieceφ a)
    (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [(Rb).dual dW])
    (inferInstance : Fintype (WordIdx (Rb).letterDim [dW])) (inferInstance : DecidableEq (WordIdx (Rb).letterDim [dW]))
    (inferInstance : Fintype (WordIdx (Rb).letterDim [(Rb).dual dW]))
    (inferInstance : DecidableEq (WordIdx (Rb).letterDim [(Rb).dual dW]))
    (cellPieceG (X := X) (E := E) a) (cellReaderCoords (X := X) (E := E) a)
    (unitValC_rdW_split a) (cPA a) (cPB a) (I.cellPiece_hV a)
    D hUL s hcopy

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Both turned actions of the blocks on a live slot piece as scalars forming a partition of `1`, from the operators
of the cut units on the range of the cut reader** (Lemma 15.17, the checking rule): the value `T_k` of the left turned
action of the cut unit, extended by the identity of `Wᵛ`, acts on the nonzero copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` by the
scalar `σ_k`, and the extended `T_k` compose there as the blocks and sum to `1` there; likewise the value `D_k` of the
right turned action, carried through `W`, with the scalars `σ'_k`. -/
theorem CellBentData.turnedBlockScalars_of_ops (I : CellBentData Y Np R' X E) {c₀ : (Rb).Reg → X.L.K}
    (hcC : (Rb).IsCentral c₀) (a : Fin (Ib).datum.slotMatePieces) (v : I.cw.vacua.V) (hV : VCa ≠ 0)
    (TL : I.cw.vacua.ι v → Matrix ((Rb).Reg × WordIdx (Rb).letterDim [dW]) ((Rb).Reg × WordIdx (Rb).letterDim [dW]) ℂ)
    (hTLv : ∀ k, (Rb).unitValC (lawsb) (RecordDatum.stateActO (lawsb)
        (RecordDatum.ocomp (lawsb) (I.cw.vacua.Q v k) (I.cw.vacua.unit v))
        (I.cw.vacua.turnedSideR I.bp I.ξ v k I.hH)) = TL k)
    (σ : I.cw.vacua.ι v → X.L.K)
    (hTL : ∀ k, leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) * VCa = X.L.complexEmbedding (σ k) • VCa)
    (hidL : ∀ k, leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) *
        (leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) * VCa) =
      leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) * VCa)
    (horL : ∀ i k, i ≠ k → leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL i) *
        (leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) * VCa) = 0)
    (hsumL : ∑ k, leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k) * VCa = VCa)
    (DR : I.cw.vacua.ι v → Matrix ((Rb).Reg × WordIdx (Rb).letterDim [(Rb).dual dW])
      ((Rb).Reg × WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ)
    (hDRv : ∀ k, (Rb).unitValC (lawsb) (RecordDatum.stateActRO (lawsb)
        (RecordDatum.ocomp (lawsb) (I.cw.vacua.Q v k) (I.cw.vacua.unit v))
        (I.cw.vacua.turnedSideL I.bp I.ξ v k I.hH)) = DR k)
    (σ' : I.cw.vacua.ι v → X.L.K)
    (hTR : ∀ k, RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) * VCa =
      X.L.complexEmbedding (σ' k) • VCa)
    (hidR : ∀ k, RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) *
        (RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) * VCa) =
      RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) * VCa)
    (horR : ∀ i k, i ≠ k → RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR i) *
        (RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) * VCa) = 0)
    (hsumR : ∑ k, RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k) * VCa = VCa) :
    I.PieceBlockScalars c₀ a v I.turnedTL ∧ I.PieceBlockScalars c₀ a v I.turnedTR := by
  classical
  obtain ⟨h1, h2, h3⟩ := RecordDatum.scalars_partition_of_ops X.L.complexEmbedding _ hV
    (fun k => leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW]) (TL k)) σ hTL
    (fun i k => by
      by_cases h : i = k
      · subst h
        simp only [eq_self_iff_true, ite_true]
        exact hidL i
      · simp only [h, ite_false]
        exact horL i k h) hsumL
  obtain ⟨h1', h2', h3'⟩ := RecordDatum.scalars_partition_of_ops X.L.complexEmbedding _ hV
    (fun k => RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW]) (DR k)) σ' hTR
    (fun i k => by
      by_cases h : i = k
      · subst h
        simp only [eq_self_iff_true, ite_true]
        exact hidR i
      · simp only [h, ite_false]
        exact horR i k h) hsumR
  exact ⟨⟨σ, h1, h2, h3, fun k => I.pieceTurnedTL_copy hcC a v k (TL k) (hTLv k) _ (hTL k)⟩,
    ⟨σ', h1', h2', h3', fun k => I.pieceTurnedTR_copy_op hcC a v k (DR k) (hDRv k) _ (hTR k)⟩⟩

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
