module

public import SymPlGH.Problem.Marked.MarkedMirrorValue
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions

/-!
# The reflected record at the sewing cut

Reflect and move the cut so the original exterior block still
precedes the original seam block. Each block reads in reverse.
The same support and colour pins are used for conjugation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- Reverse the positions inside each of the two adjacent intervals. -/
def reverseMarkedBlocks (a b : ℕ) : Fin (a+b) → Fin (a+b) :=
  fun i => (Fin.cast (Nat.add_comm b a) ((finAddFlip : Fin (b+a) ≃ Fin (a+b)).symm i)).rev

/-- Reversing marked blocks sends the kept block `i` to the kept block `i.rev`. -/
@[simp] theorem reverseMarkedBlocks_kept {a b : ℕ} (i : Fin a) :
    reverseMarkedBlocks a b (Fin.castAdd b i) = Fin.castAdd b i.rev := by
  have flip : (finAddFlip : Fin (b+a) ≃ Fin (a+b)).symm (Fin.castAdd b i) = Fin.natAdd b i :=
    Equiv.symm_apply_eq _ |>.mpr (finAddFlip_apply_natAdd i b).symm
  unfold reverseMarkedBlocks
  rw [flip]
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_cast,Fin.val_natAdd,Fin.val_castAdd]
  omega

/-- Reversing marked blocks sends the seam block `i` to the seam block `i.rev`. -/
@[simp] theorem reverseMarkedBlocks_seam {a b : ℕ} (i : Fin b) :
    reverseMarkedBlocks a b (Fin.natAdd a i) = Fin.natAdd a i.rev := by
  have flip : (finAddFlip : Fin (b+a) ≃ Fin (a+b)).symm (Fin.natAdd a i) = Fin.castAdd a i :=
    Equiv.symm_apply_eq _ |>.mpr (finAddFlip_apply_castAdd i a).symm
  unfold reverseMarkedBlocks
  rw [flip]
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_cast,Fin.val_natAdd,Fin.val_castAdd]
  omega

namespace ResidueBoundaryGadget

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin (a+b) → Bool} (G : ResidueBoundaryGadget R word) (M : MarkedMirrorPlacement R)

variable {K : Type} [CommSemiring K] (read opposite : P.field.K →+* K)
  (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = opposite (P.block x y))
  (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = opposite (P.leftFields.get m x))
  (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = opposite (P.rightFields.get m y))

end ResidueBoundaryGadget

namespace FramedProductData

open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {word : Fin (a+b) → Bool}

end FramedProductData
end SymPlGH.TwoSorted
