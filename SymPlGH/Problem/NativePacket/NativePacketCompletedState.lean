module

public import SymPlGH.Problem.NativePacket.NativePacketJointCompletion
public import SymPlGH.Problem.Native.NativeRetainedFoldedOwner
public import SymPlGH.Problem.Native.NativePaidInversePairing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The completed coupon of a fixed state as one natural state

See Section 14. The jointly natural
completion `J_ψ : N_B ⊗ N_A → Y` of a fixed state `ψ` is bent along its two inputs by the genuine cups of the
inverse currents: `N_A` against `M_A` with `N_A = M_A^v`, then `N_B` against `M_B`. The result is a paid state on
`Y ⊗ M_A ⊗ M_B`, natural for both passages, whose coordinate at the two vacuum atoms is `ψ`: the trace pairing
of a current and its inverse sends the vacuum atom of the current to the vacuum atom of the inverse.
-/

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} (Y : NativeMarkedSourcePacket source one one u p X)

set_option maxRecDepth 2400 in
/-- **The completed coupon of a fixed state, bent by the inverse cups** (Lemma 14.20): for every actual
filled state `ψ` on a packet `Y` based at the source one there are currents `M_A` of `Bank_L` and `M_B` of
`Bank_R` and a paid state on `Y ⊗ M_A ⊗ M_B`, natural for the passages of both strands, whose coordinate at the
vacuum atoms of `M_A` and `M_B` is `ψ`. -/
theorem exists_packetCompletedState {ψ : X → ℂ}
    (state : (NativePacketCut.empty R embed).PaidMap Y.cut (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ (a : DL.Label) (b : DR.Label) (F : Matrix ((X × Fin L.split.blockCount) × Fin N.split.blockCount) Unit ℂ),
      let A := SelectedBankPacket.onLeft (source := source) (one := one)
        (DL.selectedBankPacket DR.control a (source one))
      let B := SelectedBankPacket.onRight (source := source) (one := one)
        (DR.selectedBankPacket DL.control b (PlacedCheckerboardSource.mirrorSource (source one) DL.control))
      Nonempty ((NativePacketCut.empty R embed).PaidMap ((Y.cut.tensor A.cut).tensor B.cut) F) ∧
      MatrixPassNatural unitCarrierPassage
        (successiveCablePassage (successiveCablePassage Y.left.operatorᴴ A.left.operatorᴴ) B.left.operatorᴴ) F ∧
      MatrixPassNatural unitCarrierPassage
        (successiveCablePassage (successiveCablePassage Y.right.operatorᴴ A.right.operatorᴴ) B.right.operatorᴴ) F ∧
      ∀ y, F ((y, DL.root), DR.root) () = ψ y := by
  obtain ⟨nB, nA, J, ⟨paidJ⟩, restores, nat_l, natR⟩ := DL.exists_packetJointCompletion DR Y state
  obtain ⟨TA⟩ := DL.exists_inverseBankVacuum DR.control nA (source one)
  obtain ⟨TB⟩ := DR.exists_inverseBankVacuum DL.control nB
    (PlacedCheckerboardSource.mirrorSource (source one) DL.control)
  let left := fun x => SelectedBankPacket.onLeft (source := source) (one := one)
    (DL.selectedBankPacket DR.control x (source one))
  let right := fun x => SelectedBankPacket.onRight (source := source) (one := one)
    (DR.selectedBankPacket DL.control x (PlacedCheckerboardSource.mirrorSource (source one) DL.control))
  let PY := NativeBodyPort.ofPacket Y
  let PA := NativeBodyPort.ofPacket (left nA)
  let PB := NativeBodyPort.ofPacket (right nB)
  let PMA := NativeBodyPort.ofPacket (left TA.inverse)
  let PMB := NativeBodyPort.ofPacket (right TB.inverse)
  have bodyNat : ∀ side, MatrixPassNatural ((PB.tensor PA).inverse side) (PY.inverse side) J := by
    intro side
    cases side
    · have unit := successiveCarrierPassage_unitary (right nB).left.operator (left nA).left.operator
        (right nB).left.unitary.1 (right nB).left.unitary.2 (left nA).left.unitary.1 (left nA).left.unitary.2
      have h := matrixCarrierNaturality_inverse _ _ J nat_l unit.2 Y.left.unitary.1
      rw [successiveCarrierPassage_adjoint] at h
      exact h
    · have unit := successiveCarrierPassage_unitary (right nB).right.operator (left nA).right.operator
        (right nB).right.unitary.1 (right nB).right.unitary.2 (left nA).right.unitary.1 (left nA).right.unitary.2
      have h := matrixCarrierNaturality_inverse _ _ J natR unit.2 Y.right.unitary.1
      rw [successiveCarrierPassage_adjoint] at h
      exact h
  let body : (PB.tensor PA).Paid PY := ⟨J, paidJ, bodyNat⟩
  let cupA : (NativeBodyPort.empty : NativeBodyPort R embed I).Paid (PA.tensor PMA) := by
    refine ⟨(DL.inverseEvaluationRow TA.inverse nA)ᴴ, (DL.exists_packetTraceCup nA TA.inverse).some, ?_⟩
    have natural := DL.selectedBankTraceCup_inverseNatural TA
    intro side
    cases side
    · exact natural.1
    · exact natural.2
  let cupB : (NativeBodyPort.empty : NativeBodyPort R embed I).Paid (PB.tensor PMB) := by
    refine ⟨(DR.inverseEvaluationRow TB.inverse nB)ᴴ, (DR.exists_packetTraceCup nB TB.inverse).some, ?_⟩
    have natural := DR.selectedBankTraceCup_inverseNatural TB
    intro side
    cases side
    · exact natural.2
    · exact natural.1
  let fold := ((body.foldLastInput cupA).inputAlong (NativeBodyPort.Reindex.leftUnit PB).symm).foldLastInput cupB
  refine ⟨TA.inverse, TB.inverse, fold.matrix, ⟨fold.payment⟩, fold.natural false, fold.natural true, fun y => ?_⟩
  have vacA : ∀ m, (DL.inverseEvaluationRow TA.inverse nA)ᴴ (m, DL.root) () = if m = DL.root then 1 else 0 := by
    intro m
    change star (DL.inverseTracePairing TA.inverse nA m DL.root) = _
    rw [DL.inverseTracePairing_opposite, Matrix.transpose_apply, DL.inverseTracePairing_vacuum TA m]
    split_ifs <;> simp
  have vacB : ∀ m, (DR.inverseEvaluationRow TB.inverse nB)ᴴ (m, DR.root) () = if m = DR.root then 1 else 0 := by
    intro m
    change star (DR.inverseTracePairing TB.inverse nB m DR.root) = _
    rw [DR.inverseTracePairing_opposite, Matrix.transpose_apply, DR.inverseTracePairing_vacuum TB m]
    split_ifs <;> simp
  have outer := NativeBodyPort.Paid.foldLastInput_entry
    ((body.foldLastInput cupA).inputAlong (NativeBodyPort.Reindex.leftUnit PB).symm) cupB () (y, DL.root) DR.root
  change fold.matrix ((y, DL.root), DR.root) () = _ at outer
  refine outer.trans ?_
  have inner : ∀ m, ((body.foldLastInput cupA).inputAlong (NativeBodyPort.Reindex.leftUnit PB).symm).matrix
      (y, DL.root) ((), m) = J y (m, DL.root) := by
    intro m
    change (body.foldLastInput cupA).matrix (y, DL.root) m = _
    refine (NativeBodyPort.Paid.foldLastInput_entry body cupA m y DL.root).trans ?_
    change ∑ a, J y (m, a) * (DL.inverseEvaluationRow TA.inverse nA)ᴴ (a, DL.root) () = _
    simp only [vacA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [inner]
  change ∑ m, J y (m, DL.root) * (DR.inverseEvaluationRow TB.inverse nB)ᴴ (m, DR.root) () = _
  simp only [vacB, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← restores]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.TwoSorted.NativeBankShoreData
