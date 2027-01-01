module

public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts

/-!
# One letter per label of the decorated replay

Lemma 14.34 (every letter carries the start variable of its strand) and Lemma 14.34.

At a state whose recipes hold their laws, every letter node of the decorated replay carries the letter of its label or
its dual (`derivedDeco_letters`), so the letter nodes of one label carry one letter up to the dual
(`derivedDeco_labelLetters`): the hypothesis on the labelled program of `routeStart_railSorts_strip` and
`LabelledRouteData.railSorts_strip`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (stripL : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (dd : MacroState → RecipeDatum)

/-- **The letter nodes of one label of the decorated replay carry one letter up to the dual** (Lemma 14.34), at a state
whose recipes hold their laws. -/
theorem derivedDeco_labelLetters (p : MacroState)
    (hR : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (derivedDeco NT dd) p) :
    ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ (derivedDeco NT dd).prog p →
      DecoNode.letter l' ∈ (derivedDeco NT dd).prog p → l.2 = l'.2 → l'.1 = l.1 ∨ l'.1 = dualLetter l.1 := by
  have hdd : ∀ a : Letter, dualLetter (dualLetter a) = a := fun a => by simp [dualLetter]
  intro l l' hl hl' e
  have h := derivedDeco_letters X NT carries tableSrc stripL transportLabel coreOf rail dd p hR l hl
  have h' := derivedDeco_letters X NT carries tableSrc stripL transportLabel coreOf rail dd p hR l' hl'
  rw [← e] at h'
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h'.trans h.symm)
  · exact Or.inr (by rw [h', h])
  · exact Or.inr (by rw [h', h, hdd])
  · exact Or.inl (h'.trans h.symm)

end SymPlGH.Record.Direct
