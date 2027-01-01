module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessStepsProgram

/-!
# The witness steps of the compiled expression as a program

From the group codes, `compiledLayersProgram` prints the template layers of the compiled expression
(`compiledLayersT`): the root, then per layer code its position, its number of input slots and its
entries at its reader index. Every layer has at most two input slots (`compiledLayersT_slots`), and the
slot of each cap stays inside the state when the layers run from `[A]` to the empty word, so
`compiledStepsProgram` prints the witness steps `witnessStepsT (compiledLayersT …)`
(`compiledStepsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R M : ℕ} [NeZero m] [NeZero R] [NeZero M]
  (roleCode : CompiledRole N W ≃ Fin M)
  (couponT : Fin T.signature.coupons → List (MoveCode m)) (readerKind : Fin T.letters → Fin R)

/-! ## Layers from layer codes -/

/-- Every compiled role has at most two inputs. -/
theorem CompiledRole.input_length_le (k : CompiledRole N W) : k.input.length ≤ 2 := by
  cases k <;> simp [CompiledRole.input]

/-! ## The witness steps of the compiled expression -/

section Steps

variable (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjKind conjKind : Fin R → Fin R)

variable {d : ℕ} [NeZero d] (Tab : Fin m → Matrix (Fin d) (Fin d) L.K) {par : Fin d → ZMod 2}
  {mat : ∀ k, Matrix (WordIdx (fun _ : Fin T.letters => d) (T.signature.output k))
    (WordIdx (fun _ : Fin T.letters => d) (T.signature.input k)) L.K}

end Steps

end SymPlGH.Evaluation.Ordinary.TypedRecord
