module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeBase
public import SymPlGH.Evaluation.Odd.Record.ProbePairKernel

/-!
# Agreement off the summed letters on a word without summed letters

Lemmas 14.34, 14.36 and 14.37 (the rails are the summed letters; a transport reads a travelling word of
old letters followed by a current, all off the rails), read in the labelled frame of Lemma 14.34. An
untyped selected word agreeing with a typed one off the summed letters, on a word with no summed letter, is every
untyped selected word with those letters and the positions of the typed one (`eq_of_selAgreeL_unsummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (sm : Fin R₀.letters → Bool)

/-- **On a word without summed letters, agreement off the summed letters is equality** with every selected word
carrying the letters of the word and the positions of the typed word. -/
theorem eq_of_selAgreeL_unsummed {u : List (Fin R₀.letters)} {σ σ' : TSel R₀.readerCount} {τ : SelWord RT}
    (h : SelAgreeL sm u σ τ) (hsm : ∀ a ∈ u, sm a = false) (hl : TSel.letters σ' = u)
    (hp : ∀ k, σ'.pos k = RT.posOf τ k) : σ = σ' := by
  refine TSel.eq_of_letters_pos (h.1.trans hl.symm) fun k hk => ?_
  have hku : k < u.length := by rw [← h.1]; simpa [TSel.letters] using hk
  have hu : u[k]? = some u[k] := List.getElem?_eq_getElem hku
  rw [h.2.2 k u[k] hu (hsm _ (List.getElem_mem hku)), hp]

end SymPlGH.Record.Direct
