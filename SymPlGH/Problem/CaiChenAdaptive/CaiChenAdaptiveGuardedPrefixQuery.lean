module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalGuardedProgram
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheQuery
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Guarded weighted-ray query for one physical prefix

The public Mal'tsev frame decides physical support before the
weighted-ray query. On a supported prefix, the incremental
query registers its weighted row and scans the exact partial cache.
On an unsupported prefix, the shared tagged router returns a fixed
absence answer and does not enter the scalar-query machine. This is
one nonrecursive step for a physical stack scheduler.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveGuardedPrefixQuery (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveGuardedPrefixQuery (d : ℕ) := listBitEncoding (F_caiChenAdaptiveGuardedPrefixQuery d)
abbrev Rows_caiChenAdaptiveGuardedPrefixQuery (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveGuardedPrefixQuery d)
abbrev CaiChenAdaptiveGuardedPrefixQuery.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveGuardedPrefixQuery d)
open CaiChenAdaptiveGuardedPrefixQuery
abbrev CaiChenAdaptiveGuardedPrefixQuery.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding) (Rows_caiChenAdaptiveGuardedPrefixQuery d)
noncomputable abbrev CaiChenAdaptiveGuardedPrefixQuery.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveGuardedPrefixQuery {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L) natBitEncoding
noncomputable abbrev CaiChenAdaptiveGuardedPrefixQuery.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveGuardedPrefixQuery P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveGuardedPrefixQuery d))
noncomputable abbrev CaiChenAdaptiveGuardedPrefixQuery.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveGuardedPrefixQuery.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptiveGuardedPrefixQuery d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveGuardedPrefixQuery d))))

abbrev CaiChenAdaptiveGuardedPrefixQuery.SourceValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
    List (List P.K))
abbrev CaiChenAdaptiveGuardedPrefixQuery.AnswerValue {d : ℕ}
    (P : Presentation d) :=
  Option (List (Fin d)) ×
    (List (List P.K) ×
      (ℕ × Option (List (Fin d))))

/-- Build a source packet for the lazy router. The false packet is
formed directly from the incoming physical registry and contains no
weighted scalar or cache lookup result. -/
noncomputable def publicAdaptivePrefixQueryGuardPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (SourceValue P L)
      (SourceValue P L ⊕ AnswerValue P)
      (Source P L)
      (sumBitEncoding (Source P L) (Answer P)) := by
  let S := Source P L
  let A := Answer P
  let G := Registry P
  let R := Row_caiChenAdaptiveGuardedPrefixQuery d
  let inner := prodBitEncoding (Request P L) (Cache d)
  let registry : Program _ (List (List P.K)) S G :=
    projectSecond inner G
  let noAnswer : Program _ (AnswerValue P) S A :=
    (constant S (optionBitEncoding R) none).fanout
      (registry.fanout
        (constant S
          (prodBitEncoding natBitEncoding
            (optionBitEncoding R)) (0, none)))
  let yes : Program _ _ S (sumBitEncoding S A) :=
    (sumInl S A).comp (Program.identity S)
  let no : Program _ _ S (sumBitEncoding S A) :=
    (sumInr S A).comp noAnswer
  let flag : Program _ Bool S boolBitEncoding :=
    (optionIsSome R).comp
      (publicAdaptivePhysicalExtensionProgram
        P L default operation)
  exact (selectByBool (sumBitEncoding S A)).comp
    (flag.fanout (yes.fanout no))

/-- The guard packet program dispatches on whether the prefix query applies. -/
@[simp] theorem publicAdaptivePrefixQueryGuardPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourceValue P L) :
    (publicAdaptivePrefixQueryGuardPacketProgram
      P L default operation).run source =
      if (publicAdaptivePhysicalExtensionProgram
        P L default operation).run source |>.isSome
      then Sum.inl source
      else Sum.inr (none, (source.2, (0, none))) := by
  rfl

/-- The concrete shared-layout router enters the incremental
weighted query only after the physical prefix check succeeds. -/
noncomputable def publicAdaptiveGuardedPrefixQueryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveGuardedPrefixQuery d)) P.bitEncoding) :
    Program (SourceValue P L) (AnswerValue P)
      (Source P L) (Answer P) :=
  (SymPlGH.Complexity.TM2TaggedSkipFalse.program
    (Source P L) (Answer P)
    (adaptiveMarginalPrefixTypeQueryProgram
      P L default operation scalar)).comp
    (publicAdaptivePrefixQueryGuardPacketProgram
      P L default operation)

/-- The guarded prefix query program runs the prefix query when the guard holds. -/
@[simp] theorem publicAdaptiveGuardedPrefixQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveGuardedPrefixQuery d)) P.bitEncoding)
    (source : SourceValue P L) :
    (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source =
      if (publicAdaptivePhysicalExtensionProgram
        P L default operation).run source |>.isSome
      then (adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source
      else (none, (source.2, (0, none))) := by
  change
    (SymPlGH.Complexity.TM2TaggedSkipFalse.program
      (Source P L) (Answer P)
      (adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar)).run
      ((publicAdaptivePrefixQueryGuardPacketProgram
        P L default operation).run source) = _
  rw [publicAdaptivePrefixQueryGuardPacketProgram_run]
  by_cases h : ((publicAdaptivePhysicalExtensionProgram
      P L default operation).run source).isSome = true
  · simp only [h, ite_true,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inl]
  · simp [h,
      SymPlGH.Complexity.TM2TaggedSkipFalse.program_run_inr]

/-- An unsupported prefix retains the exact input registry and
does not call the scalar query or any cache lookup. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveGuardedPrefixQuery d)) P.bitEncoding)
    (source : SourceValue P L)
    (hnone : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source = none) :
    (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source =
        (none, (source.2, (0, none))) := by
  rw [publicAdaptiveGuardedPrefixQueryProgram_run]
  simp [hnone]

/-- On a supported prefix the selected continuation is precisely
the checked incremental weighted-ray query. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_supported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (F_caiChenAdaptiveGuardedPrefixQuery d)) P.bitEncoding)
    (source : SourceValue P L)
    (hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source ≠ none) :
    (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source =
      (adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source := by
  rw [publicAdaptiveGuardedPrefixQueryProgram_run]
  cases h : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none => exact False.elim (hsome h)
  | some _ => rfl

end SymPlGH.Problem.CaiChen
