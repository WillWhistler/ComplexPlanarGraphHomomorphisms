module

public import SymPlGH.Evaluation.Odd.Structure.ChargeLetterWires
public import SymPlGH.Problem.Placed.PlacedFineCopy

/-!
# The COPY of `A_R` in the code-map bank of a fine palette (Lemma 15.16)

See Lemmas 15.16 and 17.24.

At the fine palette of a support pair, the coordinate COPY of the right colours at grade zero is a member of
the code-map bank at the right pin chart `K` (`SupportFinePalette.right_copy`): the identity of the right
charge letter of grade zero is a bank member, the normalized class product of the trivial class map (every
colour its own class, of width one) is its coordinate product, and the bank is closed under adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding controlEmbedding_complete)

variable {q : ℕ}

/-- **The COPY of `A_R` is a bank member** at the right pin chart and grade zero. -/
theorem SupportFinePalette.right_copy {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T) :
    coordinateCopy (C := Fin q) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => true)
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) 0 (Fin.append 0 0)
      (physicalPinChart (controlEmbedding q q))
      (orderedProductChart (physicalPinChart (controlEmbedding q q))
        (physicalPinChart (controlEmbedding q q))) := by
  have unitChart : phasedClassChart (id : Fin q → Fin q) 1 (fun _ => 1) = 1 := by
    ext x c
    simp [phasedClassChart, Matrix.one_apply, balancedCopyScale]
  have charge : PlacedMaskedHadamardForm.rightCyclicCharge X.palette 0 = 0 := by
    simp [PlacedMaskedHadamardForm.rightCyclicCharge]
  have wire := X.right_charge_wire 0
  rw [charge] at wire
  have product := X.palette.currentCodeMapBank_classProduct (side := true) (controlEmbedding q q)
    controlEmbedding_complete id 1 one_pos 1 (by simp [balancedCopyScale])
    (by rw [unitChart, Matrix.mul_one]; exact wire)
  simp only [unitChart, Matrix.mul_one] at product
  simpa only [conjTranspose_conjTranspose] using
    X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep product

end SymPlGH.Evaluation.Odd
