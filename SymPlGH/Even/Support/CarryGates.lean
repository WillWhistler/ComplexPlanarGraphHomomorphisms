module

public import SymPlGH.Even.Support.GateRestrict
public import SymPlGH.Even.Direct.Even.EvenTableLetters

/-!
# The gate squares of the carries for the opposite codes

See Section 14. The carry `W` of a tag on the path `a → b` carries the source cube `s_a → s_b` of its two
passages; the passage of `Q_R` through `W` is the restriction to the atoms of `Q_R` of the cable of the passage of
`A_R` on both rails (`KeyCodeRestricted`), and `c^t(Q_R, A_L)` is the restriction of the cable of `s_t`
(`codeStrandL`). The atoms of `Q_R` are kept by the cable of every passage of `A_R`
(`NativeUniformCodeModel.signedMatrixEnd_keeps_code`), in particular by that of the crossing, read as the passage of
`A_R` through the host site of `A_L` (`crossingPassage`). The mirror statement holds for `Q_L` and `A_R`.

* `crossingPassage`: a placed source crossing as a packet passage through the host site of the opposite shore.
* `carryGate_right_left`: the square of the carry for `Q_R` and `A_L`, from `c^a` to `c^b`.
* `carryGate_left_right`: the square of the carry for `Q_L` and `A_R`, from `c^a` to `c^b` at the mirrored sources.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
  FieldReaderCycle SymPlGH.Envelope Matrix
open scoped Matrix Kronecker

section Crossing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool} {colour oppositeColour : I ↪ Fin l ⊕ Fin r}

/-- Appending two zero currents gives zero. -/
theorem fin_append_zero_one :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

set_option maxHeartbeats 680000 in
/-- **A placed source crossing is a passage of its strand through the host site of the opposite
shore** (Section 14): the
strand `side` passes the host packet of the control of the opposite shore by the crossing. -/
def crossingPassage (control : CheckerboardEncoderControl R oppositeSide oppositeColour emb)
    (S : PlacedCheckerboardSource R oppositeSide side oppositeColour colour emb) :
    NativePacketPassage control.hostPacketCut side colour where
  operator := checkerboardSourceCrossing S.matrix
  blocks := checkerboardSourceCrossing_blocks S.hadamard
  placed := S.placed.castWordsAndCurrents rfl rfl fin_append_zero_one.symm fin_append_zero_one.symm
  scale := S.scale
  read := by
    rw [table_castWordsAndCurrents]
    exact S.read

end Crossing

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The carry passes `Q_R` through the gate of `A_L`** (Section 14, the case `W`, `P = Q_(s')`, `A = A_s` at
`s = L`): the passage of `Q_R` through the carry of a tag on the path `a → b`, with the passages `c^a`, `c^b` of `Q_R`
through `A_L`. -/
theorem carryGate_right_left (E : EvenTableLetters D DL DR C) (tag : RightCarryLabel period phasePeriod) :
    successiveCablePassage (C.packetAt DL.control tag).val.left.operator
        (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
          (E.codeReads (.inl (.inl tag)) .right).operator) *
        ((@id (Matrix (Fin q × Fin T.split.blockCount) (Fin T.split.blockCount × Fin q) ℂ) (codeStrandL D DL DR C tag.start .right)) ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ (@id (Matrix (Fin q × Fin T.split.blockCount) (Fin T.split.blockCount × Fin q) ℂ) (codeStrandL D DL DR C tag.finish .right))) *
        successiveCablePassage
          (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
            (E.codeReads (.inl (.inl tag)) .right).operator)
          (C.packetAt DL.control tag).val.left.operator := by
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have cube := (C.packetAt DL.control tag).val.cube
  have hR : MatrixPassNatural
      (@id (Matrix (Fine × Fin T.split.blockCount) (Fin T.split.blockCount × Fine) ℂ)
        (E.codeReads (.inl (.inl tag)) .right).operator)
      (successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (C.packetAt DL.control tag).val.right.operator) (T.codeAtomProbeChart DR.root) :=
    E.codeRestricted (.inl (.inl tag)) .right
  have ua := checkerboardSourceCrossing_unitary (C.source DL.control tag.start).hadamard
  have ub := checkerboardSourceCrossing_unitary (C.source DL.control tag.finish).hadamard
  have keepsA := T.signedMatrixEnd_keeps_code (crossingPassage DL.control (C.source DL.control tag.start))
    DR.control DR.root DR.finiteHost
  have keepsB := T.signedMatrixEnd_keeps_code (crossingPassage DL.control (C.source DL.control tag.finish))
    DR.control DR.root DR.finiteHost
  exact gateCube_oppositeCode _ _ _ _ cube ua.1 ua.2 ub.1 ub.2 (T.codeAtomProbeChart DR.root)
    (T.codeAtomProbeChart_isometry DR.root) _ hR keepsA keepsB

/-- **The carry passes `Q_L` through the gate of `A_R`** (Section 14, the case `W`, `P = Q_(s')`, `A = A_s` at
`s = R`): the passage of `Q_L` through the carry of a tag on the path `a → b`, with the passages `c^a`, `c^b` of `Q_L`
through `A_R`, read at the mirrored sources. -/
theorem carryGate_left_right (E : EvenTableLetters D DL DR C) (tag : RightCarryLabel period phasePeriod) :
    successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
          (E.codeReads (.inl (.inl tag)) .left).operator) *
        ((@id (Matrix (Fin q × Fin L.split.blockCount) (Fin L.split.blockCount × Fin q) ℂ) (codeStrandR D DL DR C tag.start .left)) ⊗ₖ (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ (@id (Matrix (Fin q × Fin L.split.blockCount) (Fin L.split.blockCount × Fin q) ℂ) (codeStrandR D DL DR C tag.finish .left))) *
        successiveCablePassage
          (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
            (E.codeReads (.inl (.inl tag)) .left).operator)
          (C.packetAt DL.control tag).val.right.operator := by
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have ua := checkerboardSourceCrossing_unitary (C.source DL.control tag.start).hadamard
  have ub := checkerboardSourceCrossing_unitary (C.source DL.control tag.finish).hadamard
  have back := (C.packetAt DL.control tag).val.cube.adjoint_sources ua.2 ub.1
  have ma : checkerboardSourceCrossing (C.source DL.control tag.start).matrixᴴ =
      (checkerboardSourceCrossing (C.source DL.control tag.start).matrix)ᴴ :=
    checkerboardSourceCrossing_conjTranspose _
  have mb : checkerboardSourceCrossing (C.source DL.control tag.finish).matrixᴴ =
      (checkerboardSourceCrossing (C.source DL.control tag.finish).matrix)ᴴ :=
    checkerboardSourceCrossing_conjTranspose _
  have cube : successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (C.packetAt DL.control tag).val.left.operator *
        (checkerboardSourceCrossing ((C.source DL.control tag.start).mirrorSource DL.control).matrix ⊗ₖ
          (1 : Matrix Fine Fine ℂ)) =
      ((1 : Matrix Fine Fine ℂ) ⊗ₖ
        checkerboardSourceCrossing ((C.source DL.control tag.finish).mirrorSource DL.control).matrix) *
        successiveCablePassage (C.packetAt DL.control tag).val.left.operator
          (C.packetAt DL.control tag).val.right.operator := by
    change _ * (checkerboardSourceCrossing (C.source DL.control tag.start).matrixᴴ ⊗ₖ _) =
      (_ ⊗ₖ checkerboardSourceCrossing (C.source DL.control tag.finish).matrixᴴ) * _
    rw [ma, mb]
    exact back
  have hL : MatrixPassNatural
      (@id (Matrix (Fine × Fin L.split.blockCount) (Fin L.split.blockCount × Fine) ℂ)
        (E.codeReads (.inl (.inl tag)) .left).operator)
      (successiveCablePassage (C.packetAt DL.control tag).val.left.operator
        (C.packetAt DL.control tag).val.left.operator) (L.codeAtomProbeChart DL.root) :=
    E.codeRestricted (.inl (.inl tag)) .left
  have va := checkerboardSourceCrossing_unitary ((C.source DL.control tag.start).mirrorSource DL.control).hadamard
  have vb := checkerboardSourceCrossing_unitary ((C.source DL.control tag.finish).mirrorSource DL.control).hadamard
  have keepsA := L.signedMatrixEnd_keeps_code
    (crossingPassage DR.control ((C.source DL.control tag.start).mirrorSource DL.control))
    DL.control DL.root DL.finiteHost
  have keepsB := L.signedMatrixEnd_keeps_code
    (crossingPassage DR.control ((C.source DL.control tag.finish).mirrorSource DL.control))
    DL.control DL.root DL.finiteHost
  exact gateCube_oppositeCode _ _ _ _ cube va.1 va.2 vb.1 vb.2 (L.codeAtomProbeChart DL.root)
    (L.codeAtomProbeChart_isometry DL.root) _ hL keepsA keepsB

end SymPlGH.Even.Support
