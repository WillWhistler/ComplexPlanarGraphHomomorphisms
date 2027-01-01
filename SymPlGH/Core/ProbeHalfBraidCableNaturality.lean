module

public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The probe half-braid under ordered carrier composition

The two code words cross the first carrier and then the second.
Their common crossing intertwines the composite if it intertwines
the two individual passages. Both original code orders are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

/-- The coefficient half-braid is naturality of the code exchange for
the two orders of crossing a single carrier. -/
theorem probeHalfBraid_iff_cableNatural [DecidableEq X]
    (cross : Matrix (V × U) (U × V) ℂ)
    (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (X × V) (V × X) ℂ) :
    ProbeHalfBraid cross p q ↔
      MatrixPassNatural (successiveCablePassage p q) (successiveCablePassage q p) cross := by
  rw [matrixPassNatural_iff_block]
  constructor
  · intro h v u
    exact (h u.1 v.2 u.2 v.1).symm
  · intro h p₀ p₁ q₀ q₁
    exact (h (q₁, p₁) (p₀, q₀)).symm

/-- The two half-braids compose on the full pair of carrier rails. -/
theorem ProbeHalfBraid.successiveCarrier
    {cross : Matrix (V × U) (U × V) ℂ}
    {p : Matrix (X × U) (U × X) ℂ} {q : Matrix (X × V) (V × X) ℂ}
    {p' : Matrix (Y × U) (U × Y) ℂ} {q' : Matrix (Y × V) (V × Y) ℂ}
    (first : ProbeHalfBraid cross p q) (second : ProbeHalfBraid cross p' q') :
    ProbeHalfBraid cross (successiveCarrierPassage p p') (successiveCarrierPassage q q') := by
  classical
  have h := MatrixPassNatural.successiveCarrier ((probeHalfBraid_iff_cableNatural cross p q).mp first)
    ((probeHalfBraid_iff_cableNatural cross p' q').mp second)
  rw [successiveCarrierPassage_successiveCablePassage,
    successiveCarrierPassage_successiveCablePassage] at h
  exact (probeHalfBraid_iff_cableNatural _ _ _).mpr h

end SymPlGH.CopyPartition
