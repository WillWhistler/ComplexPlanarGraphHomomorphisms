module

public import SymPlGH.Evaluation.Odd.Record.CarriedTraceOfCopyMoves
/-!
# The right counts of a code from the right traces at the block units (Lemma 15.17)

Lemma 15.17 (after the slide the summation over the centre has a unique surviving index, and the right trace at
that index is the counit times the normalization; at a block of `R` of size `d` the right multiplicity is `ρ d`).

The carried fibres `c Θ cᴴ = Σ_h' F_h' ⊗ L_h'` of a place `Θ = Σ_h Z_h ⊗ ρ_h` count `d` on a block unit `E_β` exactly
when the place, read against the inverse passage of the block unit, has right trace `d tr E_β`:
`Σ_h tr((Z_h ⊗ ρ_h) cᴴ (1 ⊗ E_β) c) = d tr E_β` (`sum_trace_carried_mul_of_rightTrace`). Only these traces are used:
the inverse passage of a block unit need not lie in the span of the block units tensored with the strand (an old
passage can move a point to a non-central element of a non-commutative reference). The inverse-block form
`cᴴ (1 ⊗ E_β) c = Σ_α E_α ⊗ R_(β α)` with slices counting through the parts `R_(β α)` gives the right traces
(`rightTrace_of_inverseBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {K Y H κ : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype H] [Fintype κ]
  [DecidableEq κ]

/-- **The carried fibres count `d` on a block unit, from the right trace of the place at it** (Lemma 15.17): with
`Σ_h tr((Z_h ⊗ ρ_h) cᴴ (1 ⊗ E) c) = d tr E`, the carried fibres of `c Θ cᴴ = Σ_h' F_h' ⊗ L_h'` satisfy
`Σ_h' tr F_h' · tr(L_h' E) = d tr E`. -/
theorem sum_trace_carried_mul_of_rightTrace (c : Matrix (Y × K) (K × Y) ℂ) (E : Matrix K K ℂ)
    (Z : H → Matrix K K ℂ) (ρ : H → Matrix Y Y ℂ) (d : ℂ)
    (hright : ∑ h, ((Z h ⊗ₖ ρ h) * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ E) * c)).trace = d * E.trace)
    (F : H → Matrix Y Y ℂ) (Lh : H → Matrix K K ℂ)
    (hcar : c * (∑ h, Z h ⊗ₖ ρ h) * cᴴ = ∑ h', F h' ⊗ₖ Lh h') :
    ∑ h', (F h').trace * (Lh h' * E).trace = d * E.trace := by
  have hS : ∑ h', (F h').trace * (Lh h' * E).trace =
      (c * (∑ h, Z h ⊗ₖ ρ h) * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ E)).trace := by
    rw [hcar, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]
  rw [hS, trace_conj_of_iso, Matrix.sum_mul, Matrix.trace_sum, hright]

end SymPlGH.Evaluation.Odd.Record
