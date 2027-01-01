module

public import SymPlGH.Evaluation.Odd.Record.Row.RowOkSegmentP

/-!
# The transport tokens are tokens

Lemma 14.36.

The transport tokens of an environment are indices of its tokens (`lt_of_mem_trToksP`): the transport tokens are the
indices of the token list whose tag is `2`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {E A' : Type} {eE : BitEncoding E} {eA' : BitEncoding A'}

/-- **Every transport token of an environment is below the number of its tokens.** -/
theorem lt_of_mem_trToksP (toksP : Program E (List A') eE (listBitEncoding eA'))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (e : E) {t : ℕ}
    (ht : t ∈ (trToksProgram toksP tagP).run e) : t < (toksP.run e).length := by
  rw [trToksProgram_run] at ht
  exact List.mem_range.mp (List.mem_filter.mp ht).1

end SymPlGH.Evaluation.Odd.Record
