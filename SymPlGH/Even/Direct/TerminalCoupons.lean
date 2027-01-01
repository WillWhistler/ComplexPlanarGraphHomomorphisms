module

public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.Route.RouteCatalogue

/-!
# The occurrences of the owners at a terminal state

Lemma 14.34 (every coupon not of list `1` sits at a listed type of its label; an
occurrence carries no position).

At a state whose coupons not of list `1` sit at listed types of labels whose listed types are occurrences of the
record, every coupon not of list `1` of an owner recipe is an occurrence of the record reading the letters of its words
and carrying no position (`occ_of_typed`): the occurrence half of the coupon facts of the terminal segments.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Occurrences

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool) (types : ℕ → List (Word × Word))
  (occLabel : ℕ → Prop)

/-- **The coupons not of list `1` of the owners of a typed state are occurrences of the record** (Lemma 14.34), reading
the letters of their words and carrying no position, when every listed type of an occurrence
label is one. -/
theorem occ_of_typed {p : MacroState} (typed : p.TypedOccurrences NT.listOne types)
    (labels : ∀ c ∈ macroTypedCoupons p.1, NT.listOne c.1 = false → occLabel c.1)
    (hocc : ∀ l u v, occLabel l → (u, v) ∈ types l → ∃ k, NT.occOf l u v = some k ∧
      R.signature.input k = u.map X.letterOf ∧ R.signature.output k = v.map X.letterOf ∧ carries k = false) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, NT.listOne c.1 = false →
      ∃ k, NT.occOf c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some k ∧
        R.signature.input k = (p.1.1.word c.2.1).map X.letterOf ∧
        R.signature.output k = (p.1.1.word c.2.2).map X.letterOf ∧ carries k = false := by
  intro v hv r hr c hc hl
  have hm := mem_macroTypedCoupons_recipe hv hr hc
  exact hocc c.1 _ _ (labels _ hm hl) (typed _ hm hl)

end Occurrences

end SymPlGH.Record.Direct
