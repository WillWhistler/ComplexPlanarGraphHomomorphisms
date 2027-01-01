module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalBranches
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedReturn

/-!
# Source-paid nonterminal no-insertion return

An unsupported prefix or an exact cache hit returns one exact type
row to the physical parent. The weighted registry may grow before
the return, but the cache remains unchanged.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-paid nonterminal answer that returns an exact row
preserves the projected physical-fold invariant. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_return
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hprefix : old.rows <+: updated.rows)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old (old.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old
      (fun pre =>
        (physicalPinnedNextValuesProgram d default
          operation).run ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (full : Option (List (Fin d)))
    (name : ℕ)
    (hit : Option (List (Fin d)))
    (hreturn : full = none ∨ hit.isSome = true)
    (hquery :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            old.rows.map List.ofFn) =
        (full, (updated.rows.map List.ofFn, (name, hit))))
    (hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated frame.2.1 (hit.getD []))
    (hrowNodup : (hit.getD []).Nodup) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        old.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
      ((base, (markers, rows)),
        (sourcePaidAdaptiveNonterminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, (frame :: rest, lastRow))) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  let row := hit.getD []
  have hreturned := certified_adaptive_physical_return
    P f default operation markers rows old updated
      hprefix frame rest cache row
      hexact.2.1 hexact.2.2 hfresh haligned
      hdepth hnonterminal hrowExact hrowNodup
  have hnonterminalRun :
      (sourcePaidAdaptiveNonterminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, (frame :: rest, lastRow)) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            (rest, row), cache), row)) := by
    rw [sourcePaidAdaptiveNonterminalStepProgram_run_branches,
      hquery]
    rcases hreturn with hnone | hhit
    · subst full
      simp [row, request]
    · cases hit with
      | none => cases hhit
      | some names =>
          cases full with
          | none => simp [row, request]
          | some fullRow => simp [row, request]
  dsimp only
  rw [hnonterminalRun]
  exact ⟨rfl, updated,
    hreturned.1, hreturned.2.1,
    hreturned.2.2.1, hreturned.2.2.2.1,
    hreturned.2.2.2.2.1,
    hreturned.2.2.2.2.2⟩

end SymPlGH.Problem.CaiChen
