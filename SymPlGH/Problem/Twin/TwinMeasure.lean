module

public import SymPlGH.Problem.Twin.TwinQuotient
public import Mathlib.Data.Prod.Lex

/-!
# The lexicographic GH induction measure

The first coordinate counts canonical proportional-row classes; the
second counts original colours. This is the well-founded measure. A presentation step is not declared a
descent merely because it changes the representation of a matrix.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K]

/-- The lexicographic induction measure of an interaction: the number of twin classes, then the
    number of colours. -/
noncomputable def twinMeasure {q : ℕ}
    (M : SymmetricInteraction K q) : ℕ ×ₗ ℕ :=
  toLex (Fintype.card (TwinClass M), q)

/-- The twin measure is ordered lexicographically by the number of twin classes and then the number
    of colours. -/
theorem twinMeasure_lt_iff
    {q r : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r) :
    twinMeasure M < twinMeasure N ↔
      Fintype.card (TwinClass M) <
        Fintype.card (TwinClass N) ∨
      (Fintype.card (TwinClass M) =
        Fintype.card (TwinClass N) ∧ q < r) :=
  Prod.Lex.toLex_lt_toLex

/-- An interaction with fewer twin classes has smaller twin measure. -/
theorem twinMeasure_lt_of_fewer_classes
    {q r : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (h : Fintype.card (TwinClass M) <
      Fintype.card (TwinClass N)) :
    twinMeasure M < twinMeasure N :=
  (twinMeasure_lt_iff M N).2 (Or.inl h)

/-- With equally many twin classes, fewer colours give smaller twin measure. -/
theorem twinMeasure_lt_of_fewer_colours
    {q r : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (hclasses : Fintype.card (TwinClass M) =
      Fintype.card (TwinClass N))
    (hcolours : q < r) :
    twinMeasure M < twinMeasure N :=
  (twinMeasure_lt_iff M N).2
    (Or.inr ⟨hclasses, hcolours⟩)

/-- The lexicographic order on pairs of naturals is well founded. -/
theorem twinMeasure_wellFounded :
    WellFounded ((· < ·) : (ℕ ×ₗ ℕ) → (ℕ ×ₗ ℕ) → Prop) :=
  wellFounded_lt

end SymPlGH.GHStatement
