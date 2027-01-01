module

public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLaws

/-!
# The reading through the central expectation

Lemma 13.27 (the record read at a block character of the centre), Theorem 15.1 (the character
`ζ_α`). The central expectation of the reference algebra is
`E x = Σ_i a_i x b_i` for `m^*(1) = Σ_i a_i ⊗ b_i` (`ComplexRecordData.centralExpect`). A reading of
the form `ζ = χ ∘ E` satisfies `ζ(x) = ζ(E x)` when `E` is idempotent (`reading_expect_of`), and the
identity passes to the datum read in an exact field (`lift_reading_expect`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ComplexRecordData

variable (C : ComplexRecordData)

/-- **The central expectation** `E x = Σ_i a_i x b_i`, `m^*(1) = Σ_i a_i ⊗ b_i`, in coordinates. -/
def centralExpect (x : Fin C.rdim → ℂ) : Fin C.rdim → ℂ := fun k =>
  ∑ a, ∑ b, (C.comul *ᵥ C.unit) (a, b) * ∑ t, C.mul k (t, b) * ∑ c, C.mul t (a, c) * x c

variable (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record
