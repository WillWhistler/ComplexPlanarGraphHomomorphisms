module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootInAppend
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The relative lifts of the inputs of the word nodes over an extension of the program (Section 14.10)

An expression with its ports in a word program has the same relative lifts of the inputs of its word nodes over every
extension of the program (`wordInOffsets_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws more : WordProgram)

/-- **The relative lifts of the inputs of the word nodes over an extension of the program.** -/
theorem wordInOffsets_append :
    ∀ c : CExpr R₀.signature, c.PortsBelow ws.length → wordInOffsets T X (ws ++ more) c = wordInOffsets T X ws c
  | .comp f g, h => by
      simp only [wordInOffsets]
      rw [wordInOffsets_append f h.1, wordInOffsets_append g h.2]
  | .tensor f g, h => by
      simp only [wordInOffsets]
      rw [wordInOffsets_append f h.1, wordInOffsets_append g h.2, SymPlGH.Paper.Section14Record.outLettersC_append_ports X ws more g h.2]
  | .table l s t, h => by
      simp only [wordInOffsets]
      rw [inLettersC_append X ws more _ h]
  | .identity q, h => by
      simp only [wordInOffsets]
      rw [inLettersC_append X ws more _ h]
  | .cup q, h => by
      simp only [wordInOffsets]
      rw [inLettersC_append X ws more _ h]
  | .cap q, h => by
      simp only [wordInOffsets]
      rw [inLettersC_append X ws more _ h]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

end SymPlGH.Paper.Section14Record
