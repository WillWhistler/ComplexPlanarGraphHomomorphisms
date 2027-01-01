module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitSourceCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity

/-!
# Split-local physical source caps under paper Block Orthogonality

At a descending marginal split, scalar exactness is needed only at
that split. Paper BO bounds the actual registry by `d`, so both the
mutable state and complete source-capped state have the same encoded
bit bounds as in the finite-frame calculation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

private noncomputable abbrev StaticEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding
      (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (physicalTypeSearchSourceEncoding d)

/-- Under block orthogonality the search state is bounded by the source cap. -/
theorem adaptivePhysicalSearchState_size_le_sourceCap_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (adaptivePhysicalSearchStateEncoding P).size
      (registry.rows.map List.ofFn,
        ((stack, cache), lastRow)) ≤
      (adaptivePhysicalSourceCapProgram P L
        scalarConstant exponent).run
          (base, (markers, rows)) := by
  let f := originalSplitMarginal P L base hcount
  have hregistry : registry.rows.length ≤ d :=
    registry.length_le_domain_of_paperBO P L hBO f
      (originalSplitMarginal_realizable P L
        base hcount)
  have hscalarBits :=
    originalSplitMarginal_scalar_size_le_at
      P L scalar base hcount hscalar
      scalarConstant exponent houtput
  have hstate :=
    adaptivePhysicalSearchState_size_le_cap
      P f registry hregistry
      (scalarConstant *
        (adaptiveOriginalScalarInputBitBudget
          P L base
            (originalMarginalPrefixArity P L base) +
          1) ^ exponent)
      hscalarBits stack hstack cache hcache
      lastRow hlast
  rw [adaptivePhysicalSourceCapProgram_run,
    hlen]
  exact hstate

/-- Under block orthogonality, the full adaptive state is bounded by the source cap. -/
theorem publicAdaptivePhysicalFullState_size_le_sourceCap_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (publicAdaptivePhysicalFullStateEncoding P L).size
      ((base, (markers, rows)),
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow))) ≤
      (publicAdaptivePhysicalFullSourceCapProgram
        P L scalarConstant exponent).run
          (base, (markers, rows)) := by
  have hmutable :=
    adaptivePhysicalSearchState_size_le_sourceCap_at_of_paperBO
      P L hBO scalar scalarConstant exponent houtput
      base hcount hscalar markers hlen rows registry
      stack hstack cache hcache lastRow hlast
  rw [publicAdaptivePhysicalFullSourceCapProgram_run]
  rw [prodBitEncoding_size]
  change
    2 * (StaticEncoding P L).size
        (base, (markers, rows)) + 1 +
      (adaptivePhysicalSearchStateEncoding P).size
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow)) ≤
    2 * (StaticEncoding P L).size
        (base, (markers, rows)) + 1 +
      (adaptivePhysicalSourceCapProgram P L
        scalarConstant exponent).run
          (base, (markers, rows))
  omega


end SymPlGH.Problem.CaiChen
