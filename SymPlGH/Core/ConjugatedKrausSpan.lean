module

public import SymPlGH.Core.MixedProbeCableSpan

/-!
# The physical Choi projection and the conjugated Kraus span

The quarter-turn conjugates each Kraus column in the displayed
physical matrix order. Its calibrated projector therefore reads
exactly the span of the coefficient-conjugated channel factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {I Z : Type*} [Fintype I] [Fintype Z]

/-- The fixed space of a calibrated Choi projection is the span
of the conjugated Kraus columns in the original coordinates. -/
theorem fixed_iff_mem_conjugatedKrausSpan
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (Q : Matrix (I×I) (I×I) ℂ) (projection : IsIdempotentElem Q)
    (c : ℂ) (live : c ≠ 0) (read : adjacentChoiOperator (normalizedGramChannel U mass) = c • Q)
    (v : I×I → ℂ) :
    Q *ᵥ v = v ↔ v ∈ krausColumnSpan (U.map (starRingEnd ℂ)) := by
  let F := krausColumnFactor (U.map (starRingEnd ℂ))
  have factor : adjointAdjacentFactor U = F := by
    ext ⟨i,j⟩ z
    rfl
  have mass_live : (mass : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have gram : F*Fᴴ = ((mass : ℂ)*c) • Q := by
    rw [adjacentChoiOperator_normalizedGramChannel,factor] at read
    have h := congrArg ((mass : ℂ) • ·) read
    simpa only [smul_smul,mul_inv_cancel₀ mass_live,one_smul] using h
  rw [fixed_of_factorGram_iff_mulVec F Q projection _ (mul_ne_zero mass_live live) gram]
  change (∃ coeff : Z → ℂ, v = F *ᵥ coeff) ↔ v ∈ Submodule.span ℂ (Set.range F.col)
  rw [← Matrix.range_mulVecLin]
  constructor
  · rintro ⟨coeff,h⟩
    exact ⟨coeff,h.symm⟩
  · rintro ⟨coeff,h⟩
    exact ⟨coeff,h.symm⟩

end SymPlGH.CopyPartition
