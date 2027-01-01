module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.NormalizedKrausChannel
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentOpposite
public import SymPlGH.Core.RestrictedMixedProbeCable

/-!
# Construct the compressed encoder from current data

The Kraus span supplies occupancy of the curried return.
On the own side restrict the literal mixed passage. On
the opposite side use the transition between the row and
column charts of the same current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X M : Type*} [Fintype C] [DecidableEq C] [Fintype X] [Fintype M]

/-- The opposite host passage uses the two charts in their
physical order. -/
def checkerboardCurrentOppositePassage (scale : ℂ) (J : Matrix (C × C) M ℂ) :
    Matrix (M × C) (C × M) ℂ :=
  (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentLeftChart scale J

variable [DecidableEq M]

/-- The opposite passage built from current data is charted by the current right chart. -/
theorem checkerboardCurrentOppositePassage_chart (scale : ℂ) (J : Matrix (C × C) M ℂ)
    (iso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (range : ∀ v : C × M → ℂ, ∃ u : M × C → ℂ,
      checkerboardCurrentRightChart scale J *ᵥ u = checkerboardCurrentLeftChart scale J *ᵥ v) :
    checkerboardCurrentRightChart scale J * checkerboardCurrentOppositePassage scale J =
      checkerboardCurrentLeftChart scale J := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨u, read⟩ := range v
  let R := checkerboardCurrentRightChart scale J
  let L := checkerboardCurrentLeftChart scale J
  change (R * (Rᴴ * L)) *ᵥ v = L *ᵥ v
  change R *ᵥ u = L *ᵥ v at read
  change Rᴴ * R = 1 at iso
  rw [← Matrix.mulVec_mulVec v R, ← Matrix.mulVec_mulVec v Rᴴ L, ← read,
    Matrix.mulVec_mulVec u Rᴴ R, iso, Matrix.one_mulVec]

variable [DecidableEq X]

end SymPlGH.CopyPartition
