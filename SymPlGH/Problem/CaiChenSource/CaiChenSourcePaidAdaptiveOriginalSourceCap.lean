module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorSearchContext
public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketStackBitCap
public import SymPlGH.Problem.CaiChen.CaiChenLowerPhysicalSourceBitCap
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalRegistryBitCap
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCapGrowth

/-!
# Original-source bound for an adaptive successor state

A source-paid packet stack, a source-sized physical frame, and an
exact adaptive registry/cache state have one bit bound in the
original checked CSP. The frame and mutable-state invariants are
explicit premises so this bound applies to each certified controller
prefix without depending on the controller implementation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

set_option maxHeartbeats 1000000

/-- The bit encoding of full adaptive physical states. -/
noncomputable abbrev sourcePaidAdaptivePhysicalFullStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding
    (prodBitEncoding
      (sourcePaidPacketStackSourceEncoding P L fallback operation)
      (splitLocalClassStateEncoding d))
    (adaptivePhysicalSearchStateEncoding P)

/-- Direct bound for the retained source, physical frame, and
mutable adaptive state, measured in the original checked CSP word. -/
noncomputable def sourcePaidAdaptivePhysicalOriginalSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (sourceBits : ℕ) : ℕ :=
  let stackBits := 2 * (sourceBits *
    (completedPacketRecordSourceBudget P L sourceBits + 1) + 1)
  let frameBits := physicalClassStateBitBudget d sourceBits
    (expandedAmbientFrameRowBudget d sourceBits)
  let mutableBits := adaptivePhysicalSearchBitBudget d sourceBits
    (originalMarginalFieldSourceBitBudget P L sourceBits)
  2 * (2 * (2 * sourceBits + 1 + stackBits) + 1 + frameBits) +
    1 + mutableBits

/-- Every exact adaptive successor state satisfying the checked
frame, registry, cache, and stack invariants fits the same original
checked-CSP bit allowance. No run-time depth or cache-size advice
appears in the allowance. -/
theorem sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    registry.length_le_domain P L hfinite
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

/-- The bounded physical stack contributes polynomially many bits
for a fixed domain. -/
private theorem physicalTypeSearchStackBitBudget_poly'
    (d : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => physicalTypeSearchStackBitBudget d n)
      (fun n => n) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  unfold physicalTypeSearchStackBitBudget
  repeat' (first
    | exact hsource
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The exact partial cache contributes polynomially many bits
for a fixed domain. -/
private theorem adaptivePhysicalCacheBitBudget_poly'
    (d : ℕ) :
    PolynomiallyBoundedBy
      (fun n : ℕ => adaptivePhysicalCacheBitBudget d n)
      (fun n => n) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  unfold adaptivePhysicalCacheBitBudget
  repeat' (first
    | exact hsource
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The adaptive mutable-state cap is polynomial in the public
source length whenever its scalar-word allowance is. -/
theorem adaptivePhysicalSearchBitBudget_poly
    (d : ℕ) {scalar : ℕ → ℕ}
    (hscalar : PolynomiallyBoundedBy scalar
      (fun n : ℕ => n)) :
    PolynomiallyBoundedBy
      (fun n => adaptivePhysicalSearchBitBudget d n
        (scalar n)) (fun n => n) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  have hregistry := adaptiveRegistryBitBudget_poly d hscalar
  have hstack := physicalTypeSearchStackBitBudget_poly' d
  have hcache := adaptivePhysicalCacheBitBudget_poly' d
  unfold adaptivePhysicalSearchBitBudget
  repeat' (first
    | exact hregistry
    | exact hstack
    | exact hcache
    | exact hscalar
    | exact hsource
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The complete adaptive successor state has one fixed monomial
allowance in the original checked CSP length. -/
theorem sourcePaidAdaptivePhysicalOriginalSourceBudget_poly
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    PolynomiallyBoundedBy
      (fun n => sourcePaidAdaptivePhysicalOriginalSourceBudget
        P L n) (fun n => n) := by
  have hsource : PolynomiallyBoundedBy
      (fun n : ℕ => n) (fun n => n) :=
    polynomiallyBoundedBy_refl _
  have hrecord := completedPacketRecordSourceBudget_poly P L
  have hstack : PolynomiallyBoundedBy
      (fun n : ℕ => 2 * (n *
        (completedPacketRecordSourceBudget P L n + 1) + 1))
      (fun n => n) := by
    exact (PolynomiallyBoundedBy.const 2).mul
      ((hsource.mul
        (hrecord.add (PolynomiallyBoundedBy.const 1))).add
          (PolynomiallyBoundedBy.const 1))
  have hframe := physicalClassStateBitBudget_poly d
    (expandedAmbientFrameRowBudget_poly d)
  have hmutable := adaptivePhysicalSearchBitBudget_poly d
    (originalMarginalFieldSourceBitBudget_poly P L)
  have hsourceBits : PolynomiallyBoundedBy
      (fun n : ℕ => 2 * n + 1 +
        2 * (n * (completedPacketRecordSourceBudget P L n +
          1) + 1)) (fun n => n) :=
    (((PolynomiallyBoundedBy.const 2).mul hsource).add
      (PolynomiallyBoundedBy.const 1)).add hstack
  have hstaticBits : PolynomiallyBoundedBy
      (fun n : ℕ =>
        2 * (2 * n + 1 +
          2 * (n * (completedPacketRecordSourceBudget P L n +
            1) + 1)) + 1 +
        physicalClassStateBitBudget d n
          (expandedAmbientFrameRowBudget d n))
      (fun n => n) :=
    (((PolynomiallyBoundedBy.const 2).mul hsourceBits).add
      (PolynomiallyBoundedBy.const 1)).add hframe
  have htotal : PolynomiallyBoundedBy
      (fun n : ℕ =>
        2 * (2 * (2 * n + 1 +
          2 * (n * (completedPacketRecordSourceBudget P L n +
            1) + 1)) + 1 +
          physicalClassStateBitBudget d n
            (expandedAmbientFrameRowBudget d n)) + 1 +
        adaptivePhysicalSearchBitBudget d n
          (originalMarginalFieldSourceBitBudget P L n))
      (fun n => n) :=
    (((PolynomiallyBoundedBy.const 2).mul hstaticBits).add
      (PolynomiallyBoundedBy.const 1)).add hmutable
  simpa only [sourcePaidAdaptivePhysicalOriginalSourceBudget]
    using htotal

end SymPlGH.Problem.CaiChen
