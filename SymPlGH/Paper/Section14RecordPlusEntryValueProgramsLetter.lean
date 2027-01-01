module

public import SymPlGH.Paper.Section14RecordPlusEntryBaseCtx
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe

/-!
# The letter of a word letter as a program (Section 14.10, proof of Lemma 14.23)

The letter of `R₀` that a word letter of the compressed expansion `X` names is a program (`xLetterFinP`,
`xLetterFinP_run`), read from the number of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (letterBits)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- **The letter of a word letter**, as a program. -/
def xLetterFinP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters) :=
  (blockOfNatProgram (X.letterOf (0, false))).comp letterP

include letter_run in
theorem xLetterFinP_run (a : Letter) : (xLetterFinP X letterP).run a = X.letterOf a := by
  rw [xLetterFinP, Program.comp_run, letter_run]
  exact blockOfNatProgram_run _ _ (X.letterOf a).isLt

end SymPlGH.Paper.Section14Record
