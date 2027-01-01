module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPacketRecord
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketNormalization
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketStack
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowBridge

/-!
# Exact rows of the completed source-paid packet record

The tagged class sweep represents the actual original CSP marginal.
The scalar request later reads the stored entries and normalizes a
physical representative, yielding exact zero and pivot equations.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The normalized selector reconstructs the original suffix row
from a source-paid completed higher-class family. -/
theorem sourcePaidSuccessorNormalizedPacketSelector_exactAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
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
          operation table.val.1 pre))
    (entries : List (SplitLocalClassEntry P))
    (hfamily : IsPhysicalHigherClassEntryFamily P
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount)
      (sourcePaidSuccessorHigherPacket P L fallback operation
        default capConstant capExponent table hcount hrow)
      operation entries)
    (pre : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1) → Fin d) :
    let base := (table.val.1.val.1,
      table.val.1.val.2.length)
    let output :=
      (higherClassNormalizedPacketSelectorProgram P fallback
        operation).run (List.ofFn pre, entries)
    (output = none →
      ∀ child : Fin d,
        suffixMarginal (rawListWeight L base.1) base.2
          (List.ofFn pre ++ [child]) = 0) ∧
    (∀ (pivot : Fin d) (printed : List P.K),
      output = some (pivot, printed) →
        ∃ vector : Fin d → P.K,
          printed = List.ofFn vector ∧
          ∀ child : Fin d,
            suffixMarginal (rawListWeight L base.1) base.2
              (List.ofFn pre ++ [child]) =
            suffixMarginal (rawListWeight L base.1) base.2
              (List.ofFn pre ++ [pivot]) * vector child) := by
  dsimp only
  let base : CheckedRawCSP L × ℕ :=
    (table.val.1.val.1, table.val.1.val.2.length)
  let f := originalSplitMarginal P L base hcount
  let packet := sourcePaidSuccessorHigherPacket P L fallback
    operation default capConstant capExponent table hcount
      hrow
  have hcoord (child : Fin d) :
      suffixMarginal (rawListWeight L base.1) base.2
        (List.ofFn pre ++ [child]) =
      f (Fin.snoc pre child) := by
    have hword : List.ofFn (Fin.snoc pre child) =
        List.ofFn pre ++ [child] := by
      rw [List.ofFn_succ']
      simp
    rw [← hword]
    exact rawListWeight_suffixMarginal_eq_nonplanarMarginal
      L base.1
        (sourcePaidSuccessorPrefixArity P L fallback
          operation table.val.1 + 1)
        base.2 hcount (Fin.snoc pre child)
  obtain ⟨hzero, hsome⟩ :=
    higherClassNormalizedPacketSelector_localRows
      P f packet fallback operation hmalTsev entries
        hfamily pre
  constructor
  · intro hnone child
    rw [hcoord child]
    exact hzero hnone child
  · intro pivot printed hpacketOutput
    obtain ⟨vector, hprinted, hrowEq⟩ :=
      hsome pivot printed hpacketOutput
    refine ⟨vector, hprinted, ?_⟩
    intro child
    rw [hcoord child, hcoord pivot]
    exact hrowEq child

/-- A completed source-paid record has the exact public packet
contract at the runtime stack length. -/
theorem sourcePaidSuccessorPacketRecordProgram_hasExactRows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (hfamily : IsPhysicalHigherClassEntryFamily P
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount)
      (sourcePaidSuccessorHigherPacket P L fallback operation
        default capConstant capExponent table hcount
        (fun pre hpre =>
          sourcePaidSuccessorRowProgram_exact_on_support P L
            fallback operation capConstant capExponent
            hexactRow table.val.1 pre hpre))
      operation
      ((sourcePaidSuccessorClassSweepProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run (table, ((markers, rows), cache)))) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation table.val.1.val.1 table.val.1.val.2.length
      ((sourcePaidSuccessorPacketRecordProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run (table, ((markers, rows), cache))) := by
  rw [sourcePaidSuccessorPacketRecordProgram_run]
  constructor
  · rfl
  · intro pre hlength
    let f : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation table.val.1) → Fin d :=
      Encoding.Table.entry pre hlength
    have hword : List.ofFn f = pre :=
      Encoding.Table.ofFn_entry pre hlength
    obtain ⟨hzero, hsome⟩ :=
      sourcePaidSuccessorNormalizedPacketSelector_exactAt
        P L fallback operation hmalTsev default
        capConstant capExponent table hcount
        (fun tuple htuple =>
          sourcePaidSuccessorRowProgram_exact_on_support
            P L fallback operation capConstant capExponent
              hexactRow table.val.1 tuple htuple)
        ((sourcePaidSuccessorClassSweepProgram P L fallback
          operation default capConstant capExponent
          hexactRow reset).run
            (table, ((markers, rows), cache)))
        hfamily f
    constructor
    · intro hnone child
      rw [hword] at hzero
      exact hzero hnone child
    · intro pivot printed hpresent
      rw [hword] at hsome
      exact hsome pivot printed hpresent

end SymPlGH.Problem.CaiChen
