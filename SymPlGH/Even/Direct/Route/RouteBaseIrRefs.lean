module

public import SymPlGH.Even.Direct.Route.RouteInputsMix
public import SymPlGH.Even.Direct.Route.RouteInputsRef
public import SymPlGH.Even.Direct.TD.TDRouteLifts

/-!
# The references of the input oracle of the base

Lemma 14.37, at the typed datum (Lemmas 14.24 and 14.37). Where the typed oracle
of an inputs table at the lifts of the inputs of the word nodes is a reference, the typed term of the table with its
members read by a map (`mixSel`) is the same reference (`mixSel_map_ref`, from `mixSel_inputs_eq_of_ref`).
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

/-- **Where the typed oracle of an inputs table at the lifts of the inputs of the word nodes is a reference, the term
of the table with its members read by `val` is the same reference** (Lemmas 14.24 and 14.37). -/
theorem mixSel_map_ref (X : CompressedExpansion R₀.signature) (ws : WordProgram) (c : CExpr R₀.signature)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (off : ℕ) (hoff : off < nWord c) {i : ℕ} {g : RT.Perms}
    {fb : Bool}
    (h : tdOracleL T lo hreaders P (tableOracle turns val)
      (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) off = .ref i g fb) :
    mixSel T lo hreaders P (turns.map fun p => (p.1, p.2.map val)) (wordInOffsets T X ws c) [] off = .ref i g fb := by
  have e : (fun o => ((turns.map fun p => (p.1, p.2.map val)).lookup o).getD (.lit [])) = tableOracle turns val :=
    funext fun o => lookup_map_val (turns := turns) (val := val) o
  have href : tdOracleL T lo hreaders P (fun o => ((turns.map fun p => (p.1, p.2.map val)).lookup o).getD (.lit []))
      (inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c) off = .ref i g fb := by
    rw [e]
    exact h
  rw [mixSel_inputs_eq_of_ref T lo hreaders P X ws c _ off hoff href]
  exact href

end Inputs

end SymPlGH.Record.Direct
