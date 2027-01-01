module

public import SymPlGH.Core.TransparentFilledSourceCube
public import SymPlGH.Core.RestrictedProbePassageUnitary

/-!
# Restrict and bend the transparent state's reader
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {I H M Y : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [Fintype M] [DecidableEq M] [Fintype Y]

/-- On its occupied range a reader's bent matrix is the
ordinary transpose. The equation on the old genuine mates
then gives the original opposite-strand completion equation. -/
theorem completion_natural_of_reader
    (old : Matrix (Y × I) (I × Y) ℂ) (cable : Matrix (H × I) (I × H) ℂ)
    (J : Matrix H M ℂ) (iso : Jᴴ * J = 1)
    (G : Matrix M Y ℂ)
    (natural : cable * ((1 : Matrix I I ℂ) ⊗ₖ (J * G)) =
      ((J * G) ⊗ₖ (1 : Matrix I I ℂ)) * filledReaderPassageMate old) :
    old * ((1 : Matrix I I ℂ) ⊗ₖ Gᵀ) = (Gᵀ ⊗ₖ (1 : Matrix I I ℂ)) *
      filledReaderPassageMate (restrictProbePassage J cable) := by
  rw [matrixCarrierNaturality_iff_block] at natural ⊢
  intro y x
  have row := natural x y
  have cut := congrArg (Jᴴ * ·) row
  have compressed : passageBlock (restrictProbePassage J cable) x y * G =
      G * passageBlock (filledReaderPassageMate old) x y := by
    rw [restrictProbePassage_block]
    simp only [Matrix.mul_assoc] at cut ⊢
    rwa [← Matrix.mul_assoc Jᴴ J,iso,Matrix.one_mul] at cut
  have toOld := congrArg Matrix.transpose compressed
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at toOld
  exact toOld.symm

end SymPlGH.CopyPartition
