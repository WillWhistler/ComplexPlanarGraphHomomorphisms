module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheQuery
public import SymPlGH.Complexity.Structured.LazyConditionalFromMachine

/-!
# A source-carrying lazy adaptive cache step

The public Mal'tsev query is computed once and paired with its
source, registry, and physical cache. A supplied shared-layout TM2
branches on its cache-hit bit. The hit continuation returns the
registered ray table, unchanged cache, and cached row. The miss
continuation is an explicit costed program and is reached only on a
miss by the shared machine. Its exactness and insertion progress are
hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveLazyCacheStep (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveLazyCacheStep (d : ℕ) := listBitEncoding (F_caiChenAdaptiveLazyCacheStep d)
abbrev Rows_caiChenAdaptiveLazyCacheStep (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveLazyCacheStep d)
abbrev CaiChenAdaptiveLazyCacheStep.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (Rows_caiChenAdaptiveLazyCacheStep d)
open CaiChenAdaptiveLazyCacheStep
abbrev CaiChenAdaptiveLazyCacheStep.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenAdaptiveLazyCacheStep d)
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveLazyCacheStep {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveLazyCacheStep P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveLazyCacheStep d))
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptiveLazyCacheStep d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveLazyCacheStep d))))
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.BranchInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (Answer P)
noncomputable abbrev CaiChenAdaptiveLazyCacheStep.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveLazyCacheStep d))

abbrev CaiChenAdaptiveLazyCacheStep.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
    List (List P.K))
abbrev CaiChenAdaptiveLazyCacheStep.AnswerValue {d : ℕ}
    (P : Presentation d) :=
  Option (List (Fin d)) ×
    (List (List P.K) ×
      (ℕ × Option (List (Fin d))))
abbrev CaiChenAdaptiveLazyCacheStep.ResultValue {d : ℕ}
    (P : Presentation d) :=
  List (List P.K) ×
    (List (List (List (Fin d))) ×
      List (Fin d))

/-- A reusable hit requires both a supported physical extension and
a cached row for its registered weighted-ray name. -/
def adaptiveExactCacheHitFlag
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    (input : SourceValue P L × AnswerValue P) : Bool :=
  input.2.1.isSome && input.2.2.2.2.isSome

/-- On a hit, retain the updated registry and original exact cache,
and return the selected cached row. -/
def adaptiveExactCacheHitResult
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    (input : SourceValue P L × AnswerValue P) :
    ResultValue P :=
  (input.2.2.1,
    (input.1.1.2, input.2.2.2.2.getD []))

/-- A source-carrying costed continuation for an exact-cache miss.
It receives the already computed query result and the original
source. Its exactness contract is stated at each valid split. -/
abbrev PublicAdaptiveExactCacheMissProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  Program (SourceValue P L × AnswerValue P)
    (ResultValue P)
    (BranchInput P L) (Result P)

/-- Compose the public adaptive query with a genuinely lazy
shared-layout cache branch. The machine resource must prove that
its selected continuation implements the hit result or the supplied
costed miss program, with branch-specific time. -/
noncomputable def publicAdaptiveLazyCacheStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveLazyCacheStep d)) P.bitEncoding)
    (miss : PublicAdaptiveExactCacheMissProgram P L)
    (machine : LazyConditionalMachine
      (BranchInput P L) (Result P)
      adaptiveExactCacheHitFlag
      adaptiveExactCacheHitResult miss.run) :
    Program (SourceValue P L) (ResultValue P)
      (Source P L) (Result P) :=
  machine.toProgram.comp
    ((Program.identity (Source P L)).fanout
      (adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar))

/-- The lazy cache step answers from the cache or runs the miss machine. -/
@[simp] theorem publicAdaptiveLazyCacheStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveLazyCacheStep d)) P.bitEncoding)
    (miss : PublicAdaptiveExactCacheMissProgram P L)
    (machine : LazyConditionalMachine
      (BranchInput P L) (Result P)
      adaptiveExactCacheHitFlag
      adaptiveExactCacheHitResult miss.run)
    (source : SourceValue P L) :
    (publicAdaptiveLazyCacheStepProgram P L
      default operation scalar miss machine).run
        source =
      let request :=
        (source,
          (adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source)
      if adaptiveExactCacheHitFlag request then
        adaptiveExactCacheHitResult request
      else miss.run request := by
  rfl

/-- The physical prefix extension is computed before any numeric
weighted-ray query. -/
noncomputable def publicAdaptivePhysicalExtensionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourceValue P L)
      (Option (List (Fin d)))
      (Source P L) (optionBitEncoding (Row_caiChenAdaptiveLazyCacheStep d)) := by
  let S := Source P L
  let Q := Request P L
  let C := Cache d
  let G := Registry P
  let B := Base_caiChenAdaptiveLazyCacheStep P L
  let R := Row_caiChenAdaptiveLazyCacheStep d
  let A := prodBitEncoding (Frame d) R
  let payload : Program _ _ S
      (prodBitEncoding Q C) :=
    projectFirst (prodBitEncoding Q C) G
  let request : Program _ _ S Q :=
    (projectFirst Q C).comp payload
  let framePre : Program _ _ S A :=
    (projectSecond B A).comp request
  exact (prefixExtensionProgram d default
    operation).comp framePre

/-- The lazy extension program ignores the cache and registry and returns the prefix extension of
    the current frame and prefix under the Mal'tsev operation. -/
@[simp] theorem publicAdaptivePhysicalExtensionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (base : CheckedRawCSP L × ℕ)
    (frame : List Unit × List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (registry : List (List P.K)) :
    (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, (frame, pre)), cache),
          registry) =
      (prefixExtensionProgram d default
        operation).run (frame, pre) := by
  rfl

noncomputable abbrev CaiChenAdaptiveLazyCacheStep.GuardInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L)
    (optionBitEncoding (Row_caiChenAdaptiveLazyCacheStep d))

/-- The outer guard tests support before entering the numeric
registration and exact-cache lookup machine. -/
def adaptivePhysicalExtensionFlag
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    (input : SourceValue P L ×
      Option (List (Fin d))) : Bool :=
  input.2.isSome

/-- An unsupported physical prefix has the exact empty type and
retains its input registry and partial exact cache. -/
def adaptiveUnsupportedCacheResult
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    (input : SourceValue P L ×
      Option (List (Fin d))) : ResultValue P :=
  (input.1.2, (input.1.1.2, []))

/-- A lazy outer guard leaves the inner numeric query out of the
unsupported branch's selected continuation. The inner program is
reached only after the physical selector returns a full extension.
The shared machine's setup proof remains an explicit resource. -/
noncomputable def publicAdaptiveGuardedCacheStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (inner : Program (SourceValue P L)
      (ResultValue P) (Source P L) (Result P))
    (machine : LazyConditionalMachine
      (GuardInput P L) (Result P)
      adaptivePhysicalExtensionFlag
      (fun input => inner.run input.1)
      adaptiveUnsupportedCacheResult) :
    Program (SourceValue P L) (ResultValue P)
      (Source P L) (Result P) :=
  machine.toProgram.comp
    ((Program.identity (Source P L)).fanout
      (publicAdaptivePhysicalExtensionProgram P L
        default operation))

/-- The guarded cache step runs the inner step when the guard holds. -/
@[simp] theorem publicAdaptiveGuardedCacheStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (inner : Program (SourceValue P L)
      (ResultValue P) (Source P L) (Result P))
    (machine : LazyConditionalMachine
      (GuardInput P L) (Result P)
      adaptivePhysicalExtensionFlag
      (fun input => inner.run input.1)
      adaptiveUnsupportedCacheResult)
    (source : SourceValue P L) :
    (publicAdaptiveGuardedCacheStepProgram
      P L default operation inner machine).run
        source =
      if (publicAdaptivePhysicalExtensionProgram
            P L default operation).run source |>.isSome
      then inner.run source
      else (source.2, (source.1.2, [])) := by
  rfl

end SymPlGH.Problem.CaiChen
