module

public import SymPlGH.Core.Checkerboard.CheckerboardSourceCableDiagonal
public import SymPlGH.Core.CopyExchangeProjection
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.MixedProbeCablePoint

/-!
# Diagonal inclusion of a one-source matrix host
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Passing the probe through the copied diagonal gives the
original crossing followed by the same diagonal inclusion. -/
theorem checkerboardSourceCrossing_coordinateCopy {H : Matrix I I ℂ} (hadamard : H.IsHadamard) :
    let S := checkerboardSourceCrossing H
    (mixedProbePassage S S * ((1 : Matrix I I ℂ) ⊗ₖ coordinateCopy) : Matrix ((I × I) × I) (I × I) ℂ) =
      (coordinateCopy ⊗ₖ (1 : Matrix I I ℂ)) * S := by
  dsimp only
  apply (matrixCarrierNaturality_iff_block _ _ _).mpr
  intro z y
  ext ⟨a,c⟩ b
  have column : (coordinateCopy (C := I)).col b = entries (Matrix.single b b (1 : ℂ)) := by
    funext ⟨p,r⟩
    simp [coordinateCopy, entries, Matrix.single, Prod.mk.injEq, eq_comm]
  change (passageBlock (mixedProbePassage (checkerboardSourceCrossing H) (checkerboardSourceCrossing H)) z y
    *ᵥ (coordinateCopy (C := I)).col b) (a,c) = _
  rw [column, mixedProbePassage_block_mulVec, mixedProbeBlock_sourceCrossing_diagonal hadamard]
  change (Matrix.diagonal fun i => checkerboardSourceCrossing H (i,z) (y,b)) a c = _
  rw [Matrix.mul_apply]
  by_cases same : a = c
  · subst c
    simp [coordinateCopy, passageBlock]
  · rw [Matrix.diagonal_apply_ne _ same]
    simp only [coordinateCopy, Prod.mk.injEq]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have different : ¬ (a = i ∧ c = i) := fun h => same (h.1.trans h.2.symm)
    simp [different]

end SymPlGH.CopyPartition
