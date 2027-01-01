module

public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# The opposite square between two occupied current charts

The input and output current each carry their own restriction
of the opposite passage. The old carrier is retained intact
as the spectator of both chart inclusions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {H O D U V : Type*} [Fintype H] [Fintype O] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq V] [DecidableEq O] [DecidableEq D]

/-- An ambient opposite square descends through the exact
input and output chart equations. The chart labels and the
original passage through the old word are retained. -/
theorem twoCurrentTransport_oppositeNaturality
    (C : Matrix (H × D) (D × H) ℂ) (W : Matrix (D × O) (O × D) ℂ)
    (S T : Matrix (H × O) (O × H) ℂ)
    (J : Matrix H U ℂ) (K : Matrix H V ℂ) (targetIso : Kᴴ * K = 1)
    (M : Matrix (U × O) (O × U) ℂ) (N : Matrix (V × O) (O × V) ℂ)
    (β : Matrix (V × D) (D × U) ℂ)
    (ambient : successiveCarrierPassage S W * ((1 : Matrix O O ℂ) ⊗ₖ C) =
      (C ⊗ₖ (1 : Matrix O O ℂ)) * successiveCarrierPassage W T)
    (transport : C * ((1 : Matrix D D ℂ) ⊗ₖ J) =
      (K ⊗ₖ (1 : Matrix D D ℂ)) * β)
    (input : T * ((1 : Matrix O O ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix O O ℂ)) * M)
    (output : S * ((1 : Matrix O O ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix O O ℂ)) * N) :
    successiveCarrierPassage N W * ((1 : Matrix O O ℂ) ⊗ₖ β) =
      (β ⊗ₖ (1 : Matrix O O ℂ)) * successiveCarrierPassage W M := by
  let idD := (1 : Matrix D D ℂ)
  have isometry : (K ⊗ₖ idD)ᴴ * (K ⊗ₖ idD) = 1 := by
    simp only [idD, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, targetIso, Matrix.one_mul, Matrix.one_kronecker_one]
  have unchanged (a b : O) : passageBlock W a b * idD = idD * passageBlock W a b := by
    simp [idD]
  have j := (matrixCarrierNaturality_iff_block M T J).mp input
  have k := (matrixCarrierNaturality_iff_block N S K).mp output
  exact matrixCarrierNaturality_of_chart
    (successiveCarrierPassage W T) (successiveCarrierPassage S W)
    (successiveCarrierPassage W M) (successiveCarrierPassage N W)
    C β (idD ⊗ₖ J) (K ⊗ₖ idD) isometry ambient transport
    (successiveCarrierPassage_hostChart_slide W T W M idD J unchanged j)
    (successiveCarrierPassage_hostChart_slide S W N W K idD k unchanged)

end SymPlGH.CopyPartition
