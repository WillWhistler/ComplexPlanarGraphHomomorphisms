module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
public import SymPlGH.Complexity.Structured.Constant

/-!
# Costed terminal outer-guard continuations

The physical support selector feeds a lazy outer guard. Its false
continuation copies the public registry and cache and prints the
empty row, using no numeric ray query. Its true continuation runs
the public adaptive query and resolves the answer with the concrete
terminal hit/miss program. Both are source-carrying `Program`s.
Their shared-layout lazy TM2 dispatch is an additional machine
construction; eager selection would run the true continuation on
unsupported input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveTerminalOuterContinuations (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveTerminalOuterContinuations (d : ℕ) := listBitEncoding (F_caiChenAdaptiveTerminalOuterContinuations d)
abbrev Rows_caiChenAdaptiveTerminalOuterContinuations (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveTerminalOuterContinuations d)
abbrev CaiChenAdaptiveTerminalOuterContinuations.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveTerminalOuterContinuations d)
open CaiChenAdaptiveTerminalOuterContinuations
abbrev CaiChenAdaptiveTerminalOuterContinuations.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (Rows_caiChenAdaptiveTerminalOuterContinuations d)
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveTerminalOuterContinuations {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveTerminalOuterContinuations P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveTerminalOuterContinuations d))
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptiveTerminalOuterContinuations d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveTerminalOuterContinuations d))))
private noncomputable abbrev BranchInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (Answer P)
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.GuardInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L)
    (optionBitEncoding (Row_caiChenAdaptiveTerminalOuterContinuations d))
noncomputable abbrev CaiChenAdaptiveTerminalOuterContinuations.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveTerminalOuterContinuations d))

abbrev CaiChenAdaptiveTerminalOuterContinuations.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
    List (List P.K))
abbrev CaiChenAdaptiveTerminalOuterContinuations.ResultValue {d : ℕ}
    (P : Presentation d) :=
  List (List P.K) ×
    (List (List (List (Fin d))) ×
      List (Fin d))

/-- The unsupported continuation is a concrete projection and
constant-empty-row program. It never calls a weighted-ray oracle. -/
noncomputable def publicAdaptiveUnsupportedTerminalProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      (SourceValue P L × Option (List (Fin d)))
      (ResultValue P)
      (GuardInput P L) (Result P) := by
  let In := GuardInput P L
  let S := Source P L
  let Q := Request P L
  let C := Cache d
  let G := Registry P
  let R := Row_caiChenAdaptiveTerminalOuterContinuations d
  let source : Program _ (SourceValue P L)
      In S :=
    projectFirst S (optionBitEncoding R)
  let registry : Program _
      (List (List P.K)) In G :=
    (projectSecond (prodBitEncoding Q C) G).comp
      source
  let payload : Program _ _ In
      (prodBitEncoding Q C) :=
    (projectFirst (prodBitEncoding Q C) G).comp
      source
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectSecond Q C).comp payload
  exact registry.fanout
    (cache.fanout (constant In R []))

/-- The unsupported terminal program handles a terminal query outside the support. -/
@[simp] theorem publicAdaptiveUnsupportedTerminalProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source : SourceValue P L)
    (extension : Option (List (Fin d))) :
    (publicAdaptiveUnsupportedTerminalProgram
      P L).run (source, extension) =
        (source.2, (source.1.2, [])) := by
  rfl

/-- The supported continuation is a concrete public-source query
followed by the costed terminal hit/miss resolver. It is entered
only when the outer physical guard has selected support. -/
noncomputable def publicAdaptiveSupportedTerminalProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalOuterContinuations d)) P.bitEncoding) :
    Program
      (SourceValue P L × Option (List (Fin d)))
      (ResultValue P)
      (GuardInput P L) (Result P) := by
  let S := Source P L
  let R := Row_caiChenAdaptiveTerminalOuterContinuations d
  let In := GuardInput P L
  let source : Program _ (SourceValue P L)
      In S :=
    projectFirst S (optionBitEncoding R)
  let query : Program _ _ In (Answer P) :=
    (adaptiveMarginalPrefixTypeQueryProgram
      P L default operation scalar).comp source
  exact (publicAdaptiveTerminalResolvedQueryProgram
    P L default).comp (source.fanout query)

/-- The supported terminal program ignores the given extension and resolves the terminal query on
    the adaptive prefix type query of the source. -/
@[simp] theorem publicAdaptiveSupportedTerminalProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveTerminalOuterContinuations d)) P.bitEncoding)
    (source : SourceValue P L)
    (extension : Option (List (Fin d))) :
    (publicAdaptiveSupportedTerminalProgram
      P L default operation scalar).run
        (source, extension) =
      (publicAdaptiveTerminalResolvedQueryProgram
        P L default).run
          (source,
            (adaptiveMarginalPrefixTypeQueryProgram
              P L default operation scalar).run
                source) := by
  rfl

/-- If the checked Mal'tsev physical selector finds no extension,
the concrete false continuation returns the exact empty weighted
type, retaining the input registry and cache. This proof needs no
numeric-query program or shared-layout machine. -/
theorem publicAdaptiveUnsupportedTerminalProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
      operation).run
        ((markers, rows), pre) = none) :
    let output :=
      (publicAdaptiveUnsupportedTerminalProgram
        P L).run
          (((((base, ((markers, rows), pre)),
            cache), registry.rows.map List.ofFn),
            none))
    output = (registry.rows.map List.ofFn,
      (cache, [])) ∧
    IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry pre output.2.2 := by
  have hunsupported : ∀ tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d,
      (List.ofFn tuple).take pre.length = pre →
      nonplanarRowVector
        (originalSplitMarginal P L base hcount)
        tuple = 0 := by
    intro tuple hpre
    by_contra hnonzero
    have hsupport : OriginalMarginalRowSupported
        P L base tuple := by
      change originalMarginalRowValue P L base
        tuple ≠ 0
      rw [originalSplitMarginal_row P L base
        hcount tuple]
      exact hnonzero
    obtain ⟨fullRow, hfullRow⟩ :=
      prefixExtensionProgram_complete
        default operation hmalTsev
        (OriginalMarginalRowSupported P L base)
        hpreserves markers hlen rows hrows
        hframe pre tuple hsupport hpre
    rw [hnone] at hfullRow
    cases hfullRow
  rw [publicAdaptiveUnsupportedTerminalProgram_run]
  exact ⟨rfl,
    adaptiveUnsupportedType_exact P
      (originalSplitMarginal P L base hcount)
      registry pre hunsupported⟩

end SymPlGH.Problem.CaiChen
