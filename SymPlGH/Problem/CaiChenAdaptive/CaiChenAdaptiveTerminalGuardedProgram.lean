module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalSetupPacket
public import SymPlGH.Complexity.TM2.TaggedSkipFalseProgram

/-!
# Source-carrying terminal support guard

The public source first produces the physical support packet. The left
packet enters the numeric terminal continuation; the right packet is already
the empty result and is copied directly to the output by the tagged router.
The router's exact right-run theorem establishes that the numeric continuation
is skipped on unsupported prefixes.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveTerminalGuardedProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveTerminalGuardedProgram (d : ℕ) := listBitEncoding (F_caiChenAdaptiveTerminalGuardedProgram d)
abbrev Rows_caiChenAdaptiveTerminalGuardedProgram (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveTerminalGuardedProgram d)
abbrev CaiChenAdaptiveTerminalGuardedProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveTerminalGuardedProgram d)
open CaiChenAdaptiveTerminalGuardedProgram
abbrev CaiChenAdaptiveTerminalGuardedProgram.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptiveTerminalGuardedProgram d)
noncomputable abbrev CaiChenAdaptiveTerminalGuardedProgram.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveTerminalGuardedProgram {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptiveTerminalGuardedProgram.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveTerminalGuardedProgram P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveTerminalGuardedProgram d))
noncomputable abbrev CaiChenAdaptiveTerminalGuardedProgram.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
private noncomputable abbrev GuardInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (optionBitEncoding (Row_caiChenAdaptiveTerminalGuardedProgram d))
noncomputable abbrev CaiChenAdaptiveTerminalGuardedProgram.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveTerminalGuardedProgram d))

abbrev CaiChenAdaptiveTerminalGuardedProgram.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) × List (Fin d))) ×
      List (List (List (Fin d)))) × List (List P.K))
abbrev CaiChenAdaptiveTerminalGuardedProgram.ResultValue {d : ℕ}
    (P : Presentation d) :=
  List (List P.K) ×
    (List (List (List (Fin d))) × List (Fin d))

/-- The source-only numeric continuation is entered solely on a
supported packet. The optional guard argument is ignored by the
terminal resolver, so it is supplied as a fixed empty option. -/
noncomputable def publicAdaptiveTerminalTrueSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding) :
    Program (SourceValue P L) (ResultValue P)
      (Source P L) (Result P) :=
  (publicAdaptiveSupportedTerminalProgram
    P L default operation scalar).comp
    ((Program.identity (Source P L)).fanout
      (constant (Source P L)
        (optionBitEncoding (Row_caiChenAdaptiveTerminalGuardedProgram d)) none))

/-- The true-branch terminal source program runs the supported terminal program on the source with
    no extra datum. -/
@[simp] theorem publicAdaptiveTerminalTrueSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding)
    (source : SourceValue P L) :
    (publicAdaptiveTerminalTrueSourceProgram
      P L default operation scalar).run source =
    (publicAdaptiveSupportedTerminalProgram
      P L default operation scalar).run
        (source, none) := by
  rfl

/-- The complete costed terminal outer guard uses one concrete
shared-layout router after the physical support packet. -/
noncomputable def publicAdaptiveTerminalGuardedProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding) :
    Program (SourceValue P L) (ResultValue P)
      (Source P L) (Result P) :=
  (SymPlGH.Complexity.TM2TaggedSkipFalse.program
    (Source P L) (Result P)
    (publicAdaptiveTerminalTrueSourceProgram
      P L default operation scalar)).comp
    (publicAdaptiveTerminalSetupPacketProgram
      P L default operation)

/-- The guarded terminal program runs the true-branch terminal source program when the physical
    extension program succeeds on the source, and otherwise returns the source's scalar and context
    with an empty list. -/
@[simp] theorem publicAdaptiveTerminalGuardedProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding)
    (source : SourceValue P L) :
    (publicAdaptiveTerminalGuardedProgram
      P L default operation scalar).run source =
      if (publicAdaptivePhysicalExtensionProgram
        P L default operation).run source |>.isSome
      then (publicAdaptiveTerminalTrueSourceProgram
        P L default operation scalar).run source
      else (source.2, (source.1.2, [])) := by
  change
    (SymPlGH.Complexity.TM2TaggedSkipFalse.program
      (Source P L) (Result P)
      (publicAdaptiveTerminalTrueSourceProgram
        P L default operation scalar)).run
      ((publicAdaptiveTerminalSetupPacketProgram
        P L default operation).run source) = _
  rw [publicAdaptiveTerminalSetupPacketProgram_run]
  by_cases h : ((publicAdaptivePhysicalExtensionProgram
      P L default operation).run source).isSome = true
  · simp only [h, ite_true,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inl]
  · simp [h,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inr]

/-- At a physical support hit, the concrete guarded machine returns
the checked terminal query resolver's result. This equation carries
its hit and miss exactness theorems to the public source interface. -/
theorem publicAdaptiveTerminalGuardedProgram_run_supported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding)
    (source : SourceValue P L)
    (hsupported :
      (publicAdaptivePhysicalExtensionProgram
        P L default operation).run source ≠ none) :
    (publicAdaptiveTerminalGuardedProgram
      P L default operation scalar).run source =
      (publicAdaptiveTerminalResolvedQueryProgram
        P L default).run
          (source,
            (adaptiveMarginalPrefixTypeQueryProgram
              P L default operation scalar).run source) := by
  rw [publicAdaptiveTerminalGuardedProgram_run]
  have htag :
      ((publicAdaptivePhysicalExtensionProgram
        P L default operation).run source).isSome = true := by
    cases h : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
    | none => exact False.elim (hsupported h)
    | some _ => rfl
  rw [htag]
  exact publicAdaptiveTerminalTrueSourceProgram_run
    P L default operation scalar source

/-- A checked absent physical extension follows the concrete false
route and returns the exact empty weighted type. The result preserves
the registry and cache and uses no scalar-program correctness premise. -/
theorem publicAdaptiveTerminalGuardedProgram_exact_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalGuardedProgram d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : SymPlGH.Core.MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hnone : (prefixExtensionProgram d default
      operation).run ((markers, rows), pre) = none) :
    let output :=
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)
    output = (registry.rows.map List.ofFn,
      (cache, [])) ∧
    IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry pre output.2.2 := by
  have hfalse :=
    publicAdaptiveUnsupportedTerminalProgram_exact
      P L default operation hmalTsev
      base hcount hpreserves markers hlen
      rows hrows hframe pre cache registry hnone
  have hrun :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn) =
        (registry.rows.map List.ofFn, (cache, [])) := by
    rw [publicAdaptiveTerminalGuardedProgram_run,
      publicAdaptivePhysicalExtensionProgram_run,
      hnone]
    rfl
  constructor
  · exact hrun
  · rw [hrun]
    simpa only [publicAdaptiveUnsupportedTerminalProgram_run]
      using hfalse.2

end SymPlGH.Problem.CaiChen
