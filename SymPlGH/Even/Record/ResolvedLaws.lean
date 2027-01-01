module

public import SymPlGH.Even.Record.ResolvedReaders
public import SymPlGH.Even.Record.ResolvedCups
public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotent

/-!
# The laws of the record datum on a resolved frame

Sections 13 and 15 (the opened readers), Section 14 (the mates), Section 15 (cups and caps).

On a resolved frame, with letters whose duals are the mates, the genuine cups and caps, the opened readers of the
points of the codes of the letter sorts (right linear), and the root and reading at a minimal central idempotent `e`
of the reference (`root := e`, reading `χ_e ∘ E`), the record datum satisfies all its laws
(`resolvedLaws_of_readers`). Some minimal central idempotent exists when the unit of the frame is nonzero
(`exists_resolvedLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k letters : ℕ} {dim : Fin letters → ℕ}
  {dual : Fin letters → Fin letters} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **The inputs rooted at `h` and read at `χ_e ∘ E`** (Section 15), `e` a central idempotent of the reference. -/
def ResolvedRecordInputs.withRootReading (I : ResolvedRecordInputs slots k letters dim dual)
    (Fr : ResolvedFrame (SlotPerm slots) k) (h e : Fin k → ℂ) : ResolvedRecordInputs slots k letters dim dual :=
  { I with
    root := h
    reading := ComplexRecordData.expectReadingOf Fr.mul Fr.unit (ComplexRecordData.minimalRow Fr.mul Fr.unit e) }

end SymPlGH.Even.Record
