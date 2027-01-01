module

public import SymPlGH.Even.Record.EvenReaders
public import SymPlGH.Evaluation.Odd.Record.ComplexExpectIdem
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# The reading of the even record datum through the central expectation

Lemma 17.24 and Section 15 (the character `ζ_α` of the chosen block). The even datum is read at `ζ = χ ∘ E`, `χ` a
character of the centre and `E` the central expectation (`EvenRecordInputs.withReading`). Then
`ζ(x) = ζ(E x)` (`even_reading_expect`), and in the exact field this is the field `reading_expect`
of the code legs of the record (`evenLift_reading_expect`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The even inputs read at `χ ∘ E`.** -/
def EvenRecordInputs.withReading (Λ : EvenLetterFamily F) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
    (ι : Matrix (F.Tup sort) (Fin k) ℂ) (I : EvenRecordInputs F Λ k) (χ : Fin k → ℂ) :
    EvenRecordInputs F Λ k :=
  { I with reading := ComplexRecordData.expectReadingOf (F.compMulOf sort ι) (ιᴴ *ᵥ F.frameUnit sort) χ }

variable (Λ : EvenLetterFamily F) {N : ℕ} (sort : Fin N → σ) {k : ℕ}
  (ι : Matrix (F.Tup sort) (Fin k) ℂ) (I : EvenRecordInputs F Λ k) (χ : Fin k → ℂ)

end SymPlGH.Even.Record
