module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK

/-!
# The symmetry of the crossings of two new codes from their product (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` on the ranges), Lemma 15.17.

The crossing of a new code through another, restricted to the range of the other, is unitary when the passage keeps
that range (the restricted passage laws). So the crossing of the second through the first is the adjoint of the
crossing of the first through the second on the codes as soon as the two crossings compose to the codes
(`newCross_symm_of_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **(Section 15) for two new codes from the product of their crossings**: when the passage of the first code through
the opened word of the second keeps the range of the second, and the crossing of the first through the second after
the crossing of the second through the first is the identity on the codes, the crossing of the second through the
first is the adjoint of the crossing of the first through the second on the codes. -/
theorem newCross_symm_of_mul (Os Ot : OpenedCode S)
    (hkeep : ∀ b b' : Os.code.H, passageBlock (Os.cable Ot.word) b b' * (Ot.emb * Ot.embᴴ) =
      (Ot.emb * Ot.embᴴ) * passageBlock (Os.cable Ot.word) b b')
    (hmul : newCross Os Ot * newCross Ot Os * (Ot.code.P ⊗ₖ Os.code.P) = Ot.code.P ⊗ₖ Os.code.P) :
    newCross Ot Os * (Ot.code.P ⊗ₖ Os.code.P) = (newCross Os Ot)ᴴ * (Ot.code.P ⊗ₖ Os.code.P) := by
  have hkeepX := (matrixCarrierNaturality_iff_block (Os.cable Ot.word) (Os.cable Ot.word) (Ot.emb * Ot.embᴴ)).mpr
    hkeep
  have hlaws := (Os.cable_laws Ot.word).restrictCarrier Ot.emb Ot.embIso hkeepX
  have hiso : (newCross Os Ot)ᴴ * newCross Os Ot = 1 := hlaws.iso
  calc newCross Ot Os * (Ot.code.P ⊗ₖ Os.code.P)
      = (newCross Os Ot)ᴴ * newCross Os Ot * newCross Ot Os * (Ot.code.P ⊗ₖ Os.code.P) := by
        rw [hiso, Matrix.one_mul]
    _ = (newCross Os Ot)ᴴ * (Ot.code.P ⊗ₖ Os.code.P) := by
        rw [Matrix.mul_assoc _ (newCross Os Ot), Matrix.mul_assoc, hmul]

end SymPlGH.Evaluation.Odd.Record
