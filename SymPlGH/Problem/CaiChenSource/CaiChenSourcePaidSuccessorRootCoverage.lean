module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorIncrementalRay
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveRootRayTable
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel

/-!
# Complete successor rays from an exact adaptive root

Incremental ray names are provisional while a search is running. An
exact root type certifies that every supported row has been visited.
Only then does the printed physical registry become a complete ray
table, whose names satisfy finite-type Type Partition.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured


/-- Reinterpret an exact-root registry at the runtime packet-stack
context. This does not assume a complete table during the preceding
adaptive search. -/
theorem sourcePaidSuccessorRegistry_completeTable_of_exactRoot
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry [] names) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source, registry.rows.map List.ofFn) := by
  have hbase := originalMarginalRegistry_completeTable_of_exactRoot
    P L hfinite (source.val.1, source.val.2.length)
    hcount registry names hexact
  obtain ⟨representatives, hphysical, hbound,
    hcover⟩ := hbase
  refine ⟨representatives, hphysical, hbound, ?_⟩
  intro pre hsupport
  exact hcover pre hsupport

/-- The supplied physical table's numeric labels classify exactly
the supported successor row rays. The exact-row premise is local to
this stack value; the Program itself is fixed across stack lengths. -/
theorem sourcePaidSuccessorCompleteRayLabel_eq_iff_ray_eq
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : {table : RayClassTableContext P
        (SourcePaidPacketStackSource P L fallback operation) //
      IsCompleteRayClassTable P
        (sourcePaidSuccessorPrefixArity P L fallback operation)
        (SourcePaidSuccessorRowSupported P L fallback operation)
        (sourcePaidSuccessorRowValue P L fallback operation)
        table})
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (first second : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1) → Fin d)
    (hfirst : SourcePaidSuccessorRowSupported P L fallback
      operation table.val.1 first)
    (hsecond : SourcePaidSuccessorRowSupported P L fallback
      operation table.val.1 second) :
    suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table first =
      suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table second ↔
      projectiveRay P.K
        (sourcePaidSuccessorRowValue P L fallback operation
          table.val.1 first) =
      projectiveRay P.K
        (sourcePaidSuccessorRowValue P L fallback operation
          table.val.1 second) := by
  exact suppliedRayClassLabel_eq_iff_ray_eq_at P
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (sourcePaidSuccessorPrefixArity P L fallback operation)
    (SourcePaidSuccessorRowSupported P L fallback operation)
    (sourcePaidSuccessorRowValue P L fallback operation)
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent) default table hrow
    first second hfirst hsecond

/-- Once the ray table is complete, its numeric labels have the
equal-or-disjoint prefix types required by the finite-type search.
The partition follows from the structural certificate and actual
projective-ray equality, rather than from a partial registry. -/
theorem sourcePaidSuccessorCompleteRayLabel_typePartition
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : {table : RayClassTableContext P
        (SourcePaidPacketStackSource P L fallback operation) //
      IsCompleteRayClassTable P
        (sourcePaidSuccessorPrefixArity P L fallback operation)
        (SourcePaidSuccessorRowSupported P L fallback operation)
        (sourcePaidSuccessorRowValue P L fallback operation)
        table})
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre)) :
    IsPrefixTypePartition
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table) := by
  let source := table.val.1
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  have hreal : NonplanarRealizable L
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) f :=
    originalSplitMarginal_realizable P L base hcount
  have hrowEq (pre : Fin
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) → Fin d) :
      sourcePaidSuccessorRowValue P L fallback operation
        source pre = nonplanarRowVector f pre := by
    exact originalSplitMarginal_row P L base hcount pre
  have hlabels : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table first =
        suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table second ↔
        nonplanarRowRayClass P f first =
          nonplanarRowRayClass P f second) := by
    intro first second hfirst hsecond
    have hfirst' : SourcePaidSuccessorRowSupported P L fallback
        operation source first := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source first ≠ 0
      exact (hrowEq first).symm ▸ hfirst
    have hsecond' : SourcePaidSuccessorRowSupported P L fallback
        operation source second := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source second ≠ 0
      exact (hrowEq second).symm ▸ hsecond
    have h := sourcePaidSuccessorCompleteRayLabel_eq_iff_ray_eq
      P L fallback operation default capConstant capExponent
      table hrow first second hfirst' hsecond'
    rw [hrowEq first, hrowEq second] at h
    constructor
    · intro hsame
      apply Subtype.ext
      exact h.mp hsame
    · intro hsame
      exact h.mpr (congrArg Subtype.val hsame)
  have hpartition :=
    certificate.isPrefixTypePartition_of_rayLabels P L f
      hreal _ hlabels
  have hsupportEq :
      SourcePaidSuccessorRowSupported P L fallback
        operation source =
      (fun pre => nonplanarRowVector f pre ≠ 0) := by
    funext pre
    exact propext (by
      change (sourcePaidSuccessorRowValue P L fallback
        operation source pre ≠ 0) ↔ _
      rw [hrowEq])
  rw [hsupportEq]
  exact hpartition

end SymPlGH.Problem.CaiChen
