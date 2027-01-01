module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalRegistryBitCap
public import SymPlGH.Problem.CaiChen.CaiChenMarginalFieldBitCap
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayTableSource
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSourceBuiltPackets

/-!
# Original-source arithmetic cap for actual marginal ray tables

The adaptive registry contains actual rows of one original-language
marginal. The fixed-palette coordinate-height theorem bounds each
stored field value directly from the checked CSP word. This avoids
using the scalar client's augmented input size as a recurrence.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Affine fixed-language field-word allowance for any exact
original marginal coordinate. -/
noncomputable def originalMarginalFieldSourceBitBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) : ℕ :=
  2 * (P.dimension *
    (3 * (2 * Nat.size (L.heightBase P) + 4) + 4) +
    1) +
  (6 * P.dimension *
    (Nat.size d + 2 * Nat.size (L.heightBase P))) *
      sourceBits

/-- Every coordinate of the actual split marginal fits the same
source-relative affine allowance, independently of its prefix. -/
theorem originalSplitMarginal_fieldSize_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (pre : Fin (originalMarginalPrefixArity P L base) →
      Fin d)
    (colour : Fin d) :
    P.bitEncoding.size
      ((nonplanarRowVector
        (originalSplitMarginal P L base hcount)
          pre) colour) ≤
    originalMarginalFieldSourceBitBudget P L
      ((checkedRawCSPBitEncoding L).size base.1) := by
  have hword :
      List.ofFn (Fin.snoc pre colour) =
      List.ofFn pre ++ [colour] := by
    rw [List.ofFn_succ']
    simp
  have hmarginal :=
    rawListWeight_suffixMarginal_eq_nonplanarMarginal
      L base.1
        (originalMarginalPrefixArity P L base + 1)
        base.2 hcount (Fin.snoc pre colour)
  rw [hword] at hmarginal
  change
    suffixMarginal (rawListWeight L base.1) base.2
      (List.ofFn pre ++ [colour]) =
    (nonplanarRowVector
      (originalSplitMarginal P L base hcount) pre)
        colour at hmarginal
  rw [← hmarginal]
  have hlength :
      (List.ofFn pre ++ [colour]).length + base.2 =
        base.1.val.variableCount := by
    simpa only [List.length_append, List.length_singleton,
      List.length_ofFn] using hcount
  exact rawListWeight_suffixMarginal_fieldSize_le_source
    P L base.1 base.2 (List.ofFn pre ++ [colour])
      hlength

/-- An actual bounded ray registry has a direct original-CSP word
cap. This bounds its complete framed table, including the constant
number of row and coordinate frames. -/
theorem actualOriginalMarginalRayTable_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hlength : registry.rows.length ≤ d) :
    (listBitEncoding
      (listBitEncoding P.bitEncoding)).size
        (registry.rows.map List.ofFn) ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size base.1)) := by
  exact actualMarginalRayRegistry_size_le
    P (originalSplitMarginal P L base hcount)
    registry hlength
    (originalMarginalFieldSourceBitBudget P L
      ((checkedRawCSPBitEncoding L).size base.1))
    (originalSplitMarginal_fieldSize_le_source
      P L base hcount)

/-- The actual certified table printed by the physical adaptive
controller inherits the original-CSP coordinate budget. Exact-root
semantics supplies the actual-registry provenance that the bare
projective-ray certificate does not contain. -/
theorem certifiedPhysicalRayTableSourceProgram_at_tableSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (reset : PublicAdaptivePhysicalFullState P L)
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (listBitEncoding
      (listBitEncoding P.bitEncoding)).size
        ((certifiedPhysicalRayTableSourceProgramAt P L
          hfinite default operation hmalTsev scalar
          scalarConstant exponent houtput reset).run
            source).val.val.2 ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1)) := by
  obtain ⟨hcount, hscalar, hpreserves, hlen,
    hrows, hframe⟩ := source.property
  obtain ⟨registry, hprinted, _⟩ :=
    publicAdaptivePhysicalSourceCappedFoldProgram_exact_root_at
      P L hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput reset
      source.val.1 hcount hscalar hpreserves
      source.val.2.1 hlen source.val.2.2 hrows hframe
  have hlength : registry.rows.length ≤ d :=
    registry.length_le_domain P L hfinite
      (originalSplitMarginal P L source.val.1 hcount)
      (originalSplitMarginal_realizable P L
        source.val.1 hcount)
  have htable :
      ((certifiedPhysicalRayTableSourceProgramAt P L
        hfinite default operation hmalTsev scalar
        scalarConstant exponent houtput reset).run
          source).val.val.2 =
        registry.rows.map List.ofFn := by
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val,
      certifiedPhysicalRayTableSourceProgram_run_val,
      publicAdaptivePhysicalRayTableProgram_run]
    exact hprinted
  rw [htable]
  exact actualOriginalMarginalRayTable_size_le_source
    P L source.val.1 hcount registry hlength

end SymPlGH.Problem.CaiChen
