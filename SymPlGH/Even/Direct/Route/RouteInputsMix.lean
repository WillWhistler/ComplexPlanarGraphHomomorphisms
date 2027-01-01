module

public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteBaseOracle

/-!
# The typed terms of the inputs table at the inputs of the word nodes

Lemma 14.37, at the typed datum (Lemma 14.24). The typed inputs table
of an entry holds at every offset its own typed term (`mixSel`, `otAt_tdOTabMix_mixSel`). At a word node whose input
value is a reference or empty, that term is the typed input value at the lift of the input of the node
(`mixSel_inputs_eq`), the value typed at one lift from that lift (`typedSelL_single_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **At a word node whose input value is a reference or empty the term of the inputs table is the typed input value
at the lift of the input of the node** (Lemmas 14.24 and 14.37). -/
theorem mixSel_inputs_eq (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c : CExpr R₀.signature)
    (turns : List (ℕ × DecoSel R₀ RT.Perms)) (off : ℕ) (hoff : off < nWord c)
    (hσ : (∃ j g b, (turns.lookup off).getD (.lit []) = .ref j g b) ∨ (turns.lookup off).getD (.lit []) = .lit []) :
    mixSel T lo hreaders P turns (wordInOffsets T X ws c) [] off =
      tdOracleL T lo hreaders P (fun o => (turns.lookup o).getD (.lit []))
        (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) off := by
  have hlen : off < (wordInOffsets T X ws c).length := by rw [length_wordInOffsets]; exact hoff
  have hget : (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c).getD off [] =
      [(wordInOffsets T X ws c).getD off 1] := by
    rw [inLiftsC_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen), List.getD_eq_getElem _ _ hlen]
    simp
  unfold mixSel
  simp only [List.getD_nil, Bool.false_eq_true, ↓reduceIte, tdOracleL]
  rw [hget, typedSelL_single_eq T lo hreaders P _ hσ]

end Inputs

end SymPlGH.Record.Direct
