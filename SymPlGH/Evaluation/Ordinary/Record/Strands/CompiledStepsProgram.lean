module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessStepsProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PositiveSteps

/-!
# The input slots of the compiled template layers on strands

See Section 17. A role reads at most two letters (`input_length_le_two`), so when every letter has at
most eight strands (`strandLen_le_eight`), every layer of the compiled template on strands has at most sixteen input
slots (`slots_compiledLayersS`), the bound of the layout program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- Every compiled role has at most two inputs. -/
theorem input_length_le_two (k : CompiledRole N W) : k.input.length ≤ 2 := by
  cases k <;> simp [CompiledRole.input]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
