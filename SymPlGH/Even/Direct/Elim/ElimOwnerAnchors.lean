module

public import SymPlGH.Even.Direct.Elim.ElimOwnerState

/-!
# The inner starts of an owner are typed

Lemma 14.34 (an occurrence starts the strands of its outputs, each read by a
start reader), at the typed datum (Lemma 14.37: the start reader of a label reads its start letter
at its lift).

The reader of an output letter of an occurrence of an owner recipe reads it at the lift before its place in the output
of the occurrence, the right lift of the occurrence that of its atom (`varLifts_coupon_atom`). When the reader is the
start reader of the label of the letter, the end inside the occurrence of the letter is typed by the unit
(`endTyped_occOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Occurrences

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- The place `j` of a word is read at the left lift of the word from it. -/
theorem placeLift_eq_drop (W : List (Fin R₀.letters)) (ρ : H) (j : ℕ) :
    placeLift T.σ W ρ j = leftLift T.σ (W.drop j) ρ := by
  unfold placeLift
  rw [← wordPerm_mul_leftLift_append T.σ (W.take j) (W.drop j) ρ, List.take_append_drop]

end Occurrences

end SymPlGH.Record.Direct
