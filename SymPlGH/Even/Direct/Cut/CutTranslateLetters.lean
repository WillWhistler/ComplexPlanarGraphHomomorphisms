module

public import SymPlGH.Even.Direct.Cut.CutTranslate

/-!
# The letter nodes of the translated value word

Lemma 14.23 (the values of the cut graph, operation 2: the specified constant at the missing partner of
the starting end) (the extra program of the strips).

The translation of a value word writes letter nodes only at its unit nodes, the unit letters of name `0` at the
label `(0, 0)`, and at the constant normal forms `cst c s g`, the copies of the letter `c` and of its dual at the label
`s`; the repeated decorations and concatenations add none (`letter_mem_repDeco`, `letter_mem_constCopies`). So every
letter node of the translation is a unit letter or a constant letter of a normal form (`letter_mem_translate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The constants of the normal forms -/

/-- **A constant normal form carries the constant of a base code of the program**, or its dual letter. -/
def ConstOf (fp : List (FnNode CutCode)) (c : Letter) (s : ℕ × ℕ) : Prop :=
  ∃ a, FnNode.base (CutCode.const a s) ∈ fp ∧ (c = a ∨ c = dualLetter a)

/-- A constant letter has its dual as a constant letter of the same shore. -/
theorem ConstOf.dual {fp : List (FnNode CutCode)} {c : Letter} {s : ℕ × ℕ} (h : ConstOf fp c s) :
    ConstOf fp (dualLetter c) s := by
  obtain ⟨a, ha, hc | hc⟩ := h
  · exact ⟨a, ha, Or.inr (by rw [hc])⟩
  · exact ⟨a, ha, Or.inl (by rw [hc]; simp [dualLetter])⟩

end CutGraph

end SymPlGH.Record.Direct
