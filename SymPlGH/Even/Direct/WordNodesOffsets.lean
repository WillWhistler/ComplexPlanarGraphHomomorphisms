module

public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The offsets of the word nodes of an expression

The word node of an expression at an offset `o` lies, with its own word nodes, among the word nodes of the expression:
`o + nWord J ≤ off + nWord c` (`wordNodesFit_offsets`), so at the root its offset is below the number of word nodes of
the expression (`wordNodesFit_lt_nWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The word nodes of an expression lie among its word nodes**: a word node at the offset `o` ends by the end of the
word nodes of the expression. -/
theorem wordNodesFit_offsets : ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ),
    WordNodesFit T X ws (fun _ J o => off ≤ o ∧ o + nWord J ≤ off + nWord c) ρ c off
  | ρ, .comp f g, off =>
      ⟨WordNodesFit.mono (fun _ J o h => ⟨h.1, by simp only [nWord]; omega⟩) ρ f off (wordNodesFit_offsets ρ f off),
        WordNodesFit.mono (fun _ J o h => ⟨by omega, by simp only [nWord]; omega⟩) ρ g _
          (wordNodesFit_offsets ρ g (off + nWord f))⟩
  | ρ, .tensor f g, off =>
      ⟨WordNodesFit.mono (fun _ J o h => ⟨h.1, by simp only [nWord]; omega⟩) _ f off (wordNodesFit_offsets _ f off),
        WordNodesFit.mono (fun _ J o h => ⟨by omega, by simp only [nWord]; omega⟩) ρ g _
          (wordNodesFit_offsets ρ g (off + nWord f))⟩
  | _, .table _ _ _, _ => ⟨le_rfl, le_rfl⟩
  | _, .identity _, _ => ⟨le_rfl, le_rfl⟩
  | _, .cup _, _ => ⟨le_rfl, le_rfl⟩
  | _, .cap _, _ => ⟨le_rfl, le_rfl⟩
  | _, .occ _, _ => trivial
  | _, .read _, _ => trivial
  | _, .select _, _ => trivial

/-- **At the root the offset of every word node is below the number of word nodes of the expression.** -/
theorem wordNodesFit_lt_nWord (ρ : H) (c : CExpr R₀.signature) :
    WordNodesFit T X ws (fun _ J o => IsWordNode J → o < nWord c) ρ c 0 :=
  WordNodesFit.mono (fun _ J o h hJ => by
    have h1 : 1 ≤ nWord J := by
      cases J <;> simp_all [IsWordNode, nWord]
    omega) ρ c 0 (wordNodesFit_offsets T X ws ρ c 0)

end SymPlGH.Record.Direct
