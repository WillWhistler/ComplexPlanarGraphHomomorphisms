module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalCertifiedHit
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalCertifiedBranches
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalCertifiedMiss

/-!
# Complete source-paid terminal branch under paper BO

The physical support test selects the exact empty return or a
supported weighted query. A supported query either returns an exact
cache hit or inserts the exact singleton type on a miss.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every terminal source-paid action preserves the projected
certified physical-fold invariant. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState P L
      (source.val.1, source.val.2.length) hcount markers rows
      default operation
        (((source.val.1, source.val.2.length),
          (markers, rows)),
          (printed, ((frame :: rest, cache), lastRow))))
    (hterminal : frame.2.1.length = markers.length) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        printed)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
      ((base, (markers, rows)),
        (sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)) := by
  obtain ⟨_, registry, hexact, hfresh,
    haligned, hdepth, hnonterminal, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (prefixExtensionProgram d default
      operation).run ((markers, rows), frame.2.1) with
  | none =>
      exact sourcePaidAdaptiveTerminalStepProgram_certified_unsupported
        P L fallback operation default hmalTsev
        capConstant capExponent source hcount hpreserves
        markers hlen rows hrows hframe registry frame rest
        cache lastRow hexact hfresh haligned hdepth
        hnonterminal hphysical
  | some fullRow =>
      have hsome : (prefixExtensionProgram d default
          operation).run ((markers, rows), frame.2.1) ≠ none := by
        rw [hphysical]
        simp
      cases hhit :
          ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant
              capExponent).run request).2.2.2 with
      | none =>
          exact sourcePaidAdaptiveTerminalStepProgram_certified_miss_of_paperBO
            P L hBO fallback operation default hmalTsev
            capConstant capExponent hexactRow source hcount
            hpreserves markers hlen rows hrows hframe
            registry frame rest cache lastRow hexact hfresh
            haligned hdepth hnonterminal hterminal hsome hhit
      | some names =>
          exact sourcePaidAdaptiveTerminalStepProgram_certified_hit_of_paperBO
            P L hBO fallback operation default hmalTsev
            capConstant capExponent hexactRow source hcount
            hpreserves markers hlen rows hrows hframe
            registry frame rest cache lastRow hexact hfresh
            haligned hdepth hnonterminal names hhit

end SymPlGH.Problem.CaiChen
