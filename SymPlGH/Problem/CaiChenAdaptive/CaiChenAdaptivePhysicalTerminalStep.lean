module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalGuardedProgram

/-!
# Guarded terminal query as a physical stack return

The public terminal resolver returns a registry,
cache, and exact weighted type row. This program attaches the
physical stack return to that result. The unsupported support-frame
branch yields a literal hit-style action with no cache insertion and
without entering the numeric terminal resolver.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptivePhysicalTerminalStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptivePhysicalTerminalStep (d : ℕ) := listBitEncoding (F_caiChenAdaptivePhysicalTerminalStep d)
abbrev Rows_caiChenAdaptivePhysicalTerminalStep (d : ℕ) := listBitEncoding (Row_caiChenAdaptivePhysicalTerminalStep d)
abbrev CaiChenAdaptivePhysicalTerminalStep.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptivePhysicalTerminalStep d)
open CaiChenAdaptivePhysicalTerminalStep
abbrev CaiChenAdaptivePhysicalTerminalStep.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptivePhysicalTerminalStep d)
noncomputable abbrev CaiChenAdaptivePhysicalTerminalStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptivePhysicalTerminalStep {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptivePhysicalTerminalStep.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptivePhysicalTerminalStep P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptivePhysicalTerminalStep d))
noncomputable abbrev CaiChenAdaptivePhysicalTerminalStep.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptivePhysicalTerminalStep.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptivePhysicalTerminalStep d))
abbrev CaiChenAdaptivePhysicalTerminalStep.Stack (d : ℕ) :=
  physicalTypeStackEncoding d

abbrev CaiChenAdaptivePhysicalTerminalStep.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
    List (List P.K))

/-- Apply the concrete public terminal machine and return its row
through the parent stack. The result carries the updated registry
as part of the physical mutable state. -/
noncomputable def publicAdaptivePhysicalTerminalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalTerminalStep d)) P.bitEncoding) :
    Program
      (SourceValue P L ×
        List (PhysicalTypeStackFrame d))
      (AdaptivePhysicalSearchState P)
      (prodBitEncoding (Source P L) (Stack d))
      (adaptivePhysicalSearchStateEncoding P) := by
  let In := prodBitEncoding (Source P L) (Stack d)
  let Out := Result P
  let G := Registry P
  let C := Cache d
  let R := Row_caiChenAdaptivePhysicalTerminalStep d
  let SC := prodBitEncoding (Stack d) C
  let source : Program _ (SourceValue P L)
      In (Source P L) :=
    projectFirst (Source P L) (Stack d)
  let rest : Program _
      (List (PhysicalTypeStackFrame d))
      In (Stack d) :=
    projectSecond (Source P L) (Stack d)
  let resolved : Program _
      (List (List P.K) ×
        (List (List (List (Fin d))) ×
          List (Fin d)))
      In Out :=
    (publicAdaptiveTerminalGuardedProgram
      P L default operation scalar).comp source
  let registry : Program _
      (List (List P.K)) In G :=
    (projectFirst G (prodBitEncoding C R)).comp resolved
  let cacheRow : Program _
      (List (List (List (Fin d))) × List (Fin d))
      In (prodBitEncoding C R) :=
    (projectSecond G (prodBitEncoding C R)).comp resolved
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectFirst C R).comp cacheRow
  let row : Program _ (List (Fin d)) In R :=
    (projectSecond C R).comp cacheRow
  let returned : Program _
      (List (PhysicalTypeStackFrame d))
      In (Stack d) :=
    (physicalTypeStackReturnProgram d).comp
      (rest.fanout row)
  let mutable : Program _
      (PhysicalTypeSearchState d)
      In (physicalTypeSearchStateEncoding d) :=
    (returned.fanout cache).fanout row
  exact registry.fanout mutable

/-- The terminal step resolves the guarded terminal query, returns the resolved row to the
    remaining stack, stores the updated cache, and records the row as the last row. -/
@[simp] theorem publicAdaptivePhysicalTerminalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptivePhysicalTerminalStep d)) P.bitEncoding)
    (source : SourceValue P L)
    (rest : List (PhysicalTypeStackFrame d)) :
    (publicAdaptivePhysicalTerminalStepProgram
      P L default operation scalar).run
        (source, rest) =
      let resolved :=
        (publicAdaptiveTerminalGuardedProgram
          P L default operation scalar).run source
      (resolved.1,
        (((physicalTypeStackReturnProgram d).run
            (rest, resolved.2.2), resolved.2.1),
          resolved.2.2)) := by
  rfl

end SymPlGH.Problem.CaiChen
