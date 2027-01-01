module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection

/-!
# The word of pieces of a tree state lies over its word from the letters of the word

See Lemma 15.17.

A table of pieces whose pieces at the letters of the word lie over those letters gives a word of pieces over the word
(`treeSel_map_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n p : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The word of pieces lies over the word** when the pieces at its letters lie over them. -/
theorem treeSel_map_of_mem (act : G → Fin n → ℕ → ℕ) (pieceOf : Fin n → List ℕ → Fin p)
    {base : Fin p → Fin n} {w : List (Fin n)} (hb : ∀ a ∈ w, ∀ rs, base (pieceOf a rs) = a)
    (t : Expr S [] w) (ℓ : Expr.Labels G readers t) : (treeSel act pieceOf t ℓ).map base = w := by
  apply List.ext_getElem (by simp [treeSel])
  intro i h1 h2
  simp only [treeSel, List.getElem_map, List.getElem_ofFn]
  exact hb _ (List.getElem_mem _) _

end SymPlGH.Evaluation.Odd.Record
