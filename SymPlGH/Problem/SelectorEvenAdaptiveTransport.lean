module

public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Costed adaptive transport between selector and even-degree GH

The two one-query reductions have physical bit programs and exact recovery.
The fixed-field output-size bounds discharge the guarded composition
compiler's remaining oracle-growth premise. A supplied reset source is used
only when guarding malformed answer histories.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Reduction.Exact

/-- Replace every selector query of a structured adaptive reduction by an
even-degree query, including answer-history replay and bit-cost bounds. -/
def selectorAdaptiveToEven
    {q : ℕ} (P : Presentation q)
    {Source SourceValue : Type}
    {sourceEncoding : SymPlGH.BitEncoding Source}
    {sourceValueEncoding : SymPlGH.BitEncoding SourceValue}
    {source : Source → SourceValue}
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding publicInputBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (value (selectorPresentation P)))
    (resetSource : Source) :
    StructuredAdaptiveFiniteQuery
      sourceEncoding evenGHBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (evenValue P) :=
  outer.compOfOracleOutputSize
    (selectorToEvenStructuredFiniteQuery P) resetSource
    (evenFieldValue_polynomialOutputSize P)

/-- Replace every even-degree query of a structured adaptive reduction by
its selector query, with fixed-field division after each answer batch. -/
def evenAdaptiveToSelector
    {q : ℕ} (P : Presentation q)
    {Source SourceValue : Type}
    {sourceEncoding : SymPlGH.BitEncoding Source}
    {sourceValueEncoding : SymPlGH.BitEncoding SourceValue}
    {source : Source → SourceValue}
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding evenGHBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (evenValue P))
    (resetSource : Source) :
    StructuredAdaptiveFiniteQuery
      sourceEncoding publicInputBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (value (selectorPresentation P)) :=
  outer.compOfOracleOutputSize
    (evenToSelectorStructuredFiniteQuery P) resetSource
    (selectorFieldValue_polynomialOutputSize P)

/-- Structured adaptive reductions to the selector and even-degree GH
oracles are equivalent for any fixed source problem and source encoding. -/
theorem structuredAdaptive_selector_iff_even
    {q : ℕ} (P : Presentation q)
    {Source SourceValue : Type}
    {sourceEncoding : SymPlGH.BitEncoding Source}
    {sourceValueEncoding : SymPlGH.BitEncoding SourceValue}
    {source : Source → SourceValue}
    (resetSource : Source) :
    Nonempty (StructuredAdaptiveFiniteQuery
      sourceEncoding publicInputBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (value (selectorPresentation P))) ↔
    Nonempty (StructuredAdaptiveFiniteQuery
      sourceEncoding evenGHBits.toFinEncoding
      sourceValueEncoding
      (PlanarHom.Complexity.numberFieldEncoding
        P.field.planarHomBasis).toFinEncoding
      source (evenValue P)) := by
  constructor
  · rintro ⟨outer⟩
    exact ⟨selectorAdaptiveToEven P outer resetSource⟩
  · rintro ⟨outer⟩
    exact ⟨evenAdaptiveToSelector P outer resetSource⟩

end SymPlGH.GHStatement
