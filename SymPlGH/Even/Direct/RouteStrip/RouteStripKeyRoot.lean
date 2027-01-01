module

public import SymPlGH.Even.Direct.Route.RouteNodeIntervals
public import SymPlGH.Even.Direct.Route.RouteNormP

/-!
# The keys of the strip tables of a text at its root

See Lemmas 14.36 and 14.37. At every strip table of a text other
than the transports, the merged table lists one node read forward and then as its dual; the kind of the table among
the word kinds of the text is `3`; and a condition holding at every offset below the word nodes of the text holds
there. Together these are the condition at the strip tables read by the keys of the word tables at the root of the
text (`stripKeyFit_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The condition of the keys at the strip tables of a text** (Lemmas 14.36 and 14.37): when the strip labels
are not the label of the transports, the merged table lists at every strip table one node read forward and then as
its dual (with any further condition `Qn` on the node), and `Ot` holds at every offset below the word nodes of the
text, then at every strip table the listing holds, the word kind there is `3`, and `Ot` holds at its offset. -/
theorem stripKeyFit_root (stripL : ℕ → Bool) (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    {Tm : List (ℕ × DecoSel R₀ ℕ)} {Qn : ℕ → Prop} {Ot : ℕ → Prop} (ρ : H) (c : CExpr R₀.signature)
    (hlist : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ Qn n) ρ c 0)
    (hot : ∀ off, off < nWord c → Ot off) :
    WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (wordKinds stripL trLabel c).getD off 0 = 3 ∧ Ot off) ρ c 0 := by
  refine WordNodesFit.imp_lt T X ws ρ c 0 (fun ρ' J k _ hk h => ?_)
    (WordNodesFit.and ρ c 0 hlist (wordNodesFit_kinds_self stripL trLabel T X ws ρ c))
  obtain ⟨h1, h2⟩ := h
  intro l a b hJ hsl
  obtain ⟨n, hl, -⟩ := h1 l a b hJ hsl (htr l hsl)
  refine ⟨n, hl, ?_, hot k (by omega)⟩
  rw [h2, hJ]
  simp [wordKinds, hsl, htr l hsl]

end Root

end SymPlGH.Record.Direct
