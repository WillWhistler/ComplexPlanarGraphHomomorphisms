module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorSearchContext
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayRegistryProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry

/-!
# Incremental runtime successor ray names

The checked CSP and the packet stack are ordinary runtime data. A
single fixed machine evaluates one successor row, compares it with a
physical registry, and registers a new ray when needed. This step
uses no previously complete ray table.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- Register the row of a successor prefix in a physical ray table.
The runtime stack stays in the input context while the table changes. -/
noncomputable def sourcePaidSuccessorIncrementalRayProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (RayClassTableContext P
          (SourcePaidPacketStackSource P L fallback operation) ×
        List (Fin d))
      (List (List P.K) × ℕ)
      (prodBitEncoding
        (rayClassTableContextEncoding P
          (sourcePaidPacketStackSourceEncoding P L fallback operation))
        (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        natBitEncoding) :=
  incrementalRowRayLabelProgram P
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (sourcePaidSuccessorRowProgram P L fallback operation
      capConstant capExponent)

/-- The incremental ray program registers the successor row of `pre` against the given ray
    representatives. -/
@[simp] theorem sourcePaidSuccessorIncrementalRayProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (representatives : List (List P.K))
    (pre : List (Fin d)) :
    (sourcePaidSuccessorIncrementalRayProgram P L fallback
      operation capConstant capExponent).run
        ((source, representatives), pre) =
      (registerNonzeroRowRayProgram P).run
        ((sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent).run (source, pre),
          representatives) := by
  rfl

/-- On a supported successor prefix, the program registers exactly
the semantic marginal row. The row printer's exactness is the same
fixed-language source-paid premise used by the guarded scalar client. -/
theorem sourcePaidSuccessorIncrementalRayProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (representatives : List (List P.K))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupport : SourcePaidSuccessorRowSupported P L fallback
      operation source pre) :
    (sourcePaidSuccessorIncrementalRayProgram P L fallback
      operation capConstant capExponent).run
        ((source, representatives), List.ofFn pre) =
      (registerNonzeroRowRayProgram P).run
        (List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation source pre), representatives) := by
  rw [sourcePaidSuccessorIncrementalRayProgram_run,
    sourcePaidSuccessorRowProgram_exact_on_support P L fallback
      operation capConstant capExponent hexact source pre hsupport]

/-- On a valid successor split, one physical update is exactly the
typed registry transition. Finite type bounds the assigned name by
the fixed domain, even on the first newly discovered ray. -/
theorem sourcePaidSuccessorIncrementalRayProgram_typed
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      pre ≠ 0) :
    (sourcePaidSuccessorIncrementalRayProgram P L fallback
      operation capConstant capExponent).run
        ((source, registry.rows.map List.ofFn), List.ofFn pre) =
      (((registry.register P L hfinite
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        (originalSplitMarginal_realizable P L
          (source.val.1, source.val.2.length) hcount)
        pre hnonzero).1.rows.map List.ofFn),
        (registry.register P L hfinite
          (originalSplitMarginal P L
            (source.val.1, source.val.2.length) hcount)
          (originalSplitMarginal_realizable P L
            (source.val.1, source.val.2.length) hcount)
          pre hnonzero).2.val) := by
  have hrow := originalSplitMarginal_row P L
    (source.val.1, source.val.2.length) hcount pre
  have hsupport : SourcePaidSuccessorRowSupported P L fallback
      operation source pre := by
    change originalMarginalRowValue P L
      (source.val.1, source.val.2.length) pre ≠ 0
    rw [hrow]
    exact hnonzero
  rw [sourcePaidSuccessorIncrementalRayProgram_exact P L
    fallback operation capConstant capExponent hexact
      source (registry.rows.map List.ofFn) pre hsupport]
  dsimp only [sourcePaidSuccessorRowValue]
  rw [originalSplitMarginal_row P L
    (source.val.1, source.val.2.length) hcount pre]
  exact registry.register_run P L hfinite
    (originalSplitMarginal P L
      (source.val.1, source.val.2.length) hcount)
    (originalSplitMarginal_realizable P L
      (source.val.1, source.val.2.length) hcount)
    pre hnonzero

end SymPlGH.Problem.CaiChen
