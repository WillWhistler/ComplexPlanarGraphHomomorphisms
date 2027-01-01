module

public import SymPlGH.Even.Direct.Route.RouteInputsMix

/-!
# The inputs table at the inputs of the transports

Lemma 14.37, at the typed datum (Lemma 14.24): at a transport the typed input
value is a reference to its typed source word (the transport clause of `OracleShapeT`). A typed value at a list of
lifts is a reference only when the value is (`exists_ref_of_typedSelL`), so at such an offset the term of the inputs
table is the typed input value (`mixSel_inputs_eq_of_ref`, from `mixSel_inputs_eq`).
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

/-- **A typed value at a list of lifts is a reference only when the value is a reference.** -/
theorem exists_ref_of_typedSelL : ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H) {i : ℕ} {g : RT.Perms} {fb : Bool},
    typedSelL T lo hreaders P σ ls = .ref i g fb → ∃ j g' b, σ = .ref j g' b
  | .lit _, _, _, _, _, h => by simp [typedSelL] at h
  | .ref j g b, _, _, _, _, _ => ⟨j, g, b, rfl⟩
  | .cat _ _, _, _, _, _, h => by simp [typedSelL] at h
  | .dupRef _ _ _ _, _, _, _, _, h => by simp [typedSelL] at h

/-- **At an offset where the typed input value is a reference the term of the inputs table is the typed input value**
(the transports, by the transport clause of `OracleShapeT`). -/
theorem mixSel_inputs_eq_of_ref (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c : CExpr R₀.signature)
    (turns : List (ℕ × DecoSel R₀ RT.Perms)) (off : ℕ) (hoff : off < nWord c) {i : ℕ} {g : RT.Perms} {fb : Bool}
    (href : tdOracleL T lo hreaders P (fun o => (turns.lookup o).getD (.lit []))
      (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) off = .ref i g fb) :
    mixSel T lo hreaders P turns (wordInOffsets T X ws c) [] off =
      tdOracleL T lo hreaders P (fun o => (turns.lookup o).getD (.lit []))
        (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) off :=
  mixSel_inputs_eq T lo hreaders P X ws c turns off hoff
    (Or.inl (exists_ref_of_typedSelL T lo hreaders P _ _ href))

end Inputs

end SymPlGH.Record.Direct
