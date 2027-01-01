module

public import SymPlGH.Problem.Native.NativeBankTraceMates
public import SymPlGH.Problem.NativePacket.NativePacketTracePair
public import SymPlGH.Problem.Native.NativeBodyPairedBankTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inverse-bank cup on the signed native body

The trace pairing has the same original selected atom indices as
the paid cup. The two signed probe passages are obtained from
the already placed trace mates on their respective shores.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedOwnerCut OrderedCoordinateMatrix
open scoped Matrix

private theorem traceCup_inverseNatural {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (P Q : Matrix (I × X) (X × I) ℂ) (S : Matrix X X ℂ)
    (pUnit : Pᴴ * P = 1 ∧ P * Pᴴ = 1) (qUnit : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1)
    (mate : ∀ a m, (∑ b : X, S b m • passageBlock P b a) =
      ∑ n : X, S a n • returningBlock Qᴴ n m) :
    MatrixPassNatural unitCarrierPassage (successiveCablePassage P Q) (pairingRow S)ᴴ := by
  have empty : ofEquiv (Equiv.prodComm Unit I) = unitCarrierPassage := by
    ext ⟨i,⟨⟩⟩ ⟨⟨⟩,j⟩
    simp [unitCarrierPassage,ofEquiv_apply,Matrix.one_apply]
  have pair := successiveCablePassage_unitary P Q pUnit.1 pUnit.2 qUnit.1 qUnit.2
  have close := pairingRow_natural_of_mates S Q Qᴴ P qUnit.1 mate
  rw [empty] at close
  exact close.adjoint pair.2 (unitCarrierPassage_unitary (X := I)).1

namespace NativeBankShoreData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {s t : Bool}
  {colour other : I ↪ Fin l ⊕ Fin r} {C : NativeUniformCodeModel R s colour embed}
  (D : NativeBankShoreData C) {probe : CheckerboardEncoderControl R t other embed}
  {source : PlacedCheckerboardSource R s t colour other embed}
  {x : D.Label} (T : D.InverseBankVacuum probe x source)

set_option maxRecDepth 2400 in
/-- The same trace cup commutes with both selected inverse probes.
The signed matrices are those of the actual native bank entries. -/
theorem selectedBankTraceCup_inverseNatural :
    let first := D.selectedBankPacket probe x source
    let last := D.selectedBankPacket probe T.inverse source
    let cup := (D.inverseEvaluationRow T.inverse x)ᴴ
    MatrixPassNatural unitCarrierPassage (successiveCablePassage first.own.operatorᴴ last.own.operatorᴴ) cup ∧
      MatrixPassNatural unitCarrierPassage (successiveCablePassage first.opposite.operatorᴴ last.opposite.operatorᴴ)
          cup := by
  intro first last cup
  let firstPlaced := D.placedBankEntry probe x source
  let lastPlaced := D.placedBankEntry probe T.inverse source
  let S := D.inverseTracePairing x T.inverse
  have firstOwn : ((D.labelChart x).2.tensor (hostChart D.control).2).read
      ((hostChart D.control).2.tensor (D.labelChart x).2) firstPlaced.own = first.own.operatorᴴ := by
    rw [first.ownRead]
    exact firstPlaced.ownRead
  have lastOwn : ((D.labelChart T.inverse).2.tensor (hostChart D.control).2).read
      ((hostChart D.control).2.tensor (D.labelChart T.inverse).2) lastPlaced.own = last.own.operatorᴴ := by
    rw [last.ownRead]
    exact lastPlaced.ownRead
  have firstOther : ((D.labelChart x).2.tensor (hostChart probe).2).read
      ((hostChart probe).2.tensor (D.labelChart x).2) firstPlaced.opposite = first.opposite.operatorᴴ := by
    rw [first.oppositeRead]
    exact firstPlaced.oppositeRead
  have lastOther : ((D.labelChart T.inverse).2.tensor (hostChart probe).2).read
      ((hostChart probe).2.tensor (D.labelChart T.inverse).2) lastPlaced.opposite = last.opposite.operatorᴴ := by
    rw [last.oppositeRead]
    exact lastPlaced.oppositeRead
  have pairing : cup = (pairingRow Sᵀ)ᴴ := by
    change (pairingRow (D.inverseTracePairing T.inverse x))ᴴ = _
    rw [D.inverseTracePairing_opposite]
  let left := D.own_bank_trace_mates T
  let right := D.opposite_bank_trace_mates T
  have own : ∀ a m, (∑ b, Sᵀ b m • passageBlock first.own.operatorᴴ b a) =
      ∑ n, Sᵀ a n • returningBlock last.own.operator n m := by
    have laws := left.coevaluation
    change ∀ a m, (∑ b, Sᵀ b m • passageBlock
      (((D.labelChart x).2.tensor (hostChart D.control).2).read
        ((hostChart D.control).2.tensor (D.labelChart x).2) firstPlaced.own) b a) =
      ∑ n, Sᵀ a n • returningBlock
        (((D.labelChart T.inverse).2.tensor (hostChart D.control).2).read
          ((hostChart D.control).2.tensor (D.labelChart T.inverse).2) lastPlaced.own)ᴴ n m at laws
    rw [firstOwn,lastOwn,Matrix.conjTranspose_conjTranspose] at laws
    exact laws
  have opposite : ∀ a m, (∑ b, Sᵀ b m • passageBlock first.opposite.operatorᴴ b a) =
      ∑ n, Sᵀ a n • returningBlock last.opposite.operator n m := by
    have laws := right.coevaluation
    change ∀ a m, (∑ b, Sᵀ b m • passageBlock
      (((D.labelChart x).2.tensor (hostChart probe).2).read
        ((hostChart probe).2.tensor (D.labelChart x).2) firstPlaced.opposite) b a) =
      ∑ n, Sᵀ a n • returningBlock
        (((D.labelChart T.inverse).2.tensor (hostChart probe).2).read
          ((hostChart probe).2.tensor (D.labelChart T.inverse).2) lastPlaced.opposite)ᴴ n m at laws
    rw [firstOther,lastOther,Matrix.conjTranspose_conjTranspose] at laws
    exact laws
  rw [pairing]
  refine ⟨traceCup_inverseNatural first.own.operatorᴴ last.own.operatorᴴ Sᵀ ?_ ?_ ?_,
    traceCup_inverseNatural first.opposite.operatorᴴ last.opposite.operatorᴴ Sᵀ ?_ ?_ ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using ⟨first.own.unitary.2,first.own.unitary.1⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using ⟨last.own.unitary.2,last.own.unitary.1⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using own
  · simpa only [Matrix.conjTranspose_conjTranspose] using ⟨first.opposite.unitary.2,first.opposite.unitary.1⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using ⟨last.opposite.unitary.2,last.opposite.unitary.1⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using opposite

end NativeBankShoreData
end SymPlGH.TwoSorted
