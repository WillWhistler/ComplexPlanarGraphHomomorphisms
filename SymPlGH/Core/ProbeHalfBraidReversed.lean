module

public import SymPlGH.Core.ProbeHalfBraidCableNaturality

/-!
# The half-braid of the reversed crossing

Corollary 13.8 (Section 14), Section 13 (opposite passages inverse): if the unitary crossing
`C` of two codes is a half-braid for their passages `f`, `g` through a carrier, then its inverse
`C*`, the crossing in the opposite order, is a half-braid for `g`, `f`.

* `ProbeHalfBraid.reversed`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {U V X : Type} [Fintype U] [Fintype V] [Fintype X] [DecidableEq U] [DecidableEq V] [DecidableEq X]

/-- **The reversed crossing is a half-braid**: `F_QP (C ⊗ I) = (I ⊗ C) F_PQ` with `C` unitary gives
`F_PQ (C* ⊗ I) = (I ⊗ C*) F_QP`. -/
theorem ProbeHalfBraid.reversed {C : Matrix (V × U) (U × V) ℂ}
    {f : Matrix (X × U) (U × X) ℂ} {g : Matrix (X × V) (V × X) ℂ}
    (h : ProbeHalfBraid C f g) (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1) :
    ProbeHalfBraid Cᴴ g f := by
  have natural := (probeHalfBraid_iff_cableNatural C f g).mp h
  unfold MatrixPassNatural at natural
  apply (probeHalfBraid_iff_cableNatural Cᴴ g f).mpr
  unfold MatrixPassNatural
  have k1 : (C ⊗ₖ (1 : Matrix X X ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, coiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have k2 : ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  calc successiveCablePassage f g * (Cᴴ ⊗ₖ (1 : Matrix X X ℂ))
      = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * (((1 : Matrix X X ℂ) ⊗ₖ C) * successiveCablePassage f g) *
          (Cᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [← Matrix.mul_assoc, k2, Matrix.one_mul]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * (successiveCablePassage g f * (C ⊗ₖ (1 : Matrix X X ℂ))) *
          (Cᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by rw [natural]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ Cᴴ) * successiveCablePassage g f := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, k1, Matrix.mul_one]

end SymPlGH.CopyPartition
