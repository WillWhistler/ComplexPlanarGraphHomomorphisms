module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveOriginalSourceCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity

/-!
# Source-paid adaptive state size under paper BO

The proof uses the paper-BO ray capacity for the current realized
marginal. All other terms are charged to the original CSP word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, the full adaptive state is bounded by the original source budget. -/
theorem sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (hmarkers : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrowsCount : rows.length ≤ expandedAmbientFrameRowBudget d
      ((checkedRawCSPBitEncoding L).size source.val.1))
    (hrows : ∀ row ∈ rows, row.length = markers.length)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation source)
      stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (sourcePaidAdaptivePhysicalFullStateEncoding P L fallback
      operation).size
        ((source, (markers, rows)),
          (registry.rows.map List.ofFn,
            ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.1) := by
  let S := (checkedRawCSPBitEncoding L).size source.val.1
  let stackBits := 2 * (S *
    (completedPacketRecordSourceBudget P L S + 1) + 1)
  let frameBits := physicalClassStateBitBudget d S
    (expandedAmbientFrameRowBudget d S)
  let scalarBits := originalMarginalFieldSourceBitBudget P L S
  let mutableBits := adaptivePhysicalSearchBitBudget d S scalarBits
  have hstackBits :
      (originalMarginalPacketStackEncoding P L).size
        source.val.2 ≤ stackBits :=
    originalMarginalPacketStack_size_le_source P L
      source.val.1 source.val.2 source.property.2.1
        source.property.2.2
  have hvars : source.val.1.val.variableCount ≤ S :=
    source.val.1.val.variableCount_le_complexityBitEncoding_size
  have hmarkerBits : markers.length ≤ S := by omega
  have harity : sourcePaidSuccessorPrefixArity P L
      fallback operation source ≤ S := by omega
  have hframeBits :
      (splitLocalClassStateEncoding d).size (markers, rows) ≤
        frameBits := by
    have hlocal := physicalClassState_size_le d markers.length
      (expandedAmbientFrameRowBudget d S) (markers, rows)
      rfl hrowsCount hrows
    exact hlocal.trans
      (physicalClassStateBitBudget_mono_arity d
        (expandedAmbientFrameRowBudget d S)
        markers.length S hmarkerBits)
  have hregistry : registry.rows.length ≤ d :=
    registry.length_le_domain_of_paperBO P L hBO
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      (originalSplitMarginal_realizable P L
        (source.val.1, source.val.2.length) hcount)
  have hmutableArity :
      (adaptivePhysicalSearchStateEncoding P).size
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow)) ≤
        adaptivePhysicalSearchBitBudget d
          (sourcePaidSuccessorPrefixArity P L fallback operation
            source) scalarBits :=
    adaptivePhysicalSearchState_size_le_cap P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry hregistry scalarBits
      (originalSplitMarginal_fieldSize_le_source P L
        (source.val.1, source.val.2.length) hcount)
      stack hstack cache hcache lastRow hlast
  have hmutableMono : adaptivePhysicalSearchBitBudget d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) scalarBits ≤ mutableBits := by
    dsimp only [mutableBits]
    unfold adaptivePhysicalSearchBitBudget
      physicalTypeSearchStackBitBudget
      adaptivePhysicalCacheBitBudget
    gcongr
  have hmutable :
      (adaptivePhysicalSearchStateEncoding P).size
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow)) ≤ mutableBits :=
    hmutableArity.trans hmutableMono
  have hsourceBits :
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation).size source =
          2 * S + 1 +
            (originalMarginalPacketStackEncoding P L).size
              source.val.2 := by
    simp [sourcePaidPacketStackSourceEncoding,
      BitEncoding.size, BitEncoding.restrict_encode,
      prodBitEncoding_encode, List.length_append,
      productFirstFrame_length, S]
  simp only [sourcePaidAdaptivePhysicalFullStateEncoding]
  rw [prodBitEncoding_size]
  rw [prodBitEncoding_size]
  rw [hsourceBits]
  change 2 * (2 * (2 * S + 1 +
      (originalMarginalPacketStackEncoding P L).size
        source.val.2) + 1 +
      (splitLocalClassStateEncoding d).size (markers, rows)) +
      1 + (adaptivePhysicalSearchStateEncoding P).size
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow)) ≤
    2 * (2 * (2 * S + 1 + stackBits) + 1 + frameBits) +
      1 + mutableBits
  omega


end SymPlGH.Problem.CaiChen
