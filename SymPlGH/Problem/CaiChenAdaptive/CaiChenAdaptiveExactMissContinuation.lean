module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveLazyCacheStep

/-!
# A costed adaptive exact-cache miss continuation

After a supported ray query misses the completed-type cache, a
costed deeper completion client computes the exact parent type and
threads the weighted-ray registry and cache through its child calls.
The continuation inserts that completed row at the parent level.
Correctness requires the recursive client to preserve the parent
cache level, so the original miss remains genuine after child work.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveExactMissContinuation (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveExactMissContinuation (d : ℕ) := listBitEncoding (F_caiChenAdaptiveExactMissContinuation d)
abbrev Rows_caiChenAdaptiveExactMissContinuation (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveExactMissContinuation d)
abbrev CaiChenAdaptiveExactMissContinuation.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveExactMissContinuation d)
open CaiChenAdaptiveExactMissContinuation
abbrev CaiChenAdaptiveExactMissContinuation.Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (Rows_caiChenAdaptiveExactMissContinuation d)
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev Base_caiChenAdaptiveExactMissContinuation {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base_caiChenAdaptiveExactMissContinuation P L)
    (prodBitEncoding (Frame d) (Row_caiChenAdaptiveExactMissContinuation d))
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d))))
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.BranchInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (Answer P)
noncomputable abbrev CaiChenAdaptiveExactMissContinuation.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveExactMissContinuation d))
noncomputable abbrev CompletionInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (originalMarginalClassContextEncoding P L)
    (prodBitEncoding (Cache d) (Row_caiChenAdaptiveExactMissContinuation d))

abbrev CompletionInputValue {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  ((CheckedRawCSP L × ℕ) × List (List P.K)) ×
    (List (List (List (Fin d))) ×
      List (Fin d))
abbrev CaiChenAdaptiveExactMissContinuation.ResultValue {d : ℕ}
    (P : Presentation d) :=
  List (List P.K) ×
    (List (List (List (Fin d))) ×
      List (Fin d))

/-- A source-carrying recursive completion client. Its input has
the public CSP code, suffix, growing ray registry, partial exact
cache, and requested prefix. It returns the updated state and one
completed type row. -/
abbrev PublicAdaptiveExactCompletionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  Program (CompletionInputValue P L)
    (ResultValue P)
    (CompletionInput P L) (Result P)

/-- Adapt the public query's source and updated registry to the
recursive completion client's input. -/
noncomputable def missCompletionInputProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program
      (((((CheckedRawCSP L × ℕ) ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K)) ×
        (Option (List (Fin d)) ×
          (List (List P.K) ×
            (ℕ × Option (List (Fin d))))))
      (CompletionInputValue P L)
      (BranchInput P L) (CompletionInput P L) := by
  let In := BranchInput P L
  let S := Source P L
  let A := Answer P
  let Q := Request P L
  let C := Cache d
  let G := Registry P
  let B := Base_caiChenAdaptiveExactMissContinuation P L
  let FrPre := prodBitEncoding (Frame d) (Row_caiChenAdaptiveExactMissContinuation d)
  let source : Program _ _ In S :=
    projectFirst S A
  let answer : Program _ _ In A :=
    projectSecond S A
  let payload : Program _ _ In
      (prodBitEncoding Q C) :=
    (projectFirst (prodBitEncoding Q C) G).comp
      source
  let request : Program _ _ In Q :=
    (projectFirst Q C).comp payload
  let base : Program _ (CheckedRawCSP L × ℕ)
      In B :=
    (projectFirst B FrPre).comp request
  let framePre : Program _ _ In FrPre :=
    (projectSecond B FrPre).comp request
  let pre : Program _ (List (Fin d))
      In (Row_caiChenAdaptiveExactMissContinuation d) :=
    (projectSecond (Frame d) (Row_caiChenAdaptiveExactMissContinuation d)).comp
      framePre
  let cache : Program _
      (List (List (List (Fin d))))
      In C :=
    (projectSecond Q C).comp payload
  let query : Program _ _ In
      (prodBitEncoding G
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d)))) :=
    (projectSecond (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d))
      (prodBitEncoding G
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d))))).comp answer
  let updatedRegistry : Program _
      (List (List P.K)) In G :=
    (projectFirst G
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row_caiChenAdaptiveExactMissContinuation d)))).comp query
  exact (base.fanout updatedRegistry).fanout
    (cache.fanout pre)

/-- The miss completion input program assembles the input of the completion from the source and the
    answer. -/
@[simp] theorem missCompletionInputProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (source :
      (((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))) :
    (missCompletionInputProgram P L).run
      (source, answer) =
        ((source.1.1.1, answer.2.1),
          (source.1.2, source.1.1.2.2)) := by
  rfl

/-- Insert the completed parent row into its exact-cache level.
All loops are paid by the physically encoded row and cache. -/
noncomputable def insertCompletedPrefixProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (List (Fin d) × ResultValue P)
      (ResultValue P)
      (prodBitEncoding (Row_caiChenAdaptiveExactMissContinuation d) (Result P))
      (Result P) := by
  let In := prodBitEncoding (Row_caiChenAdaptiveExactMissContinuation d) (Result P)
  let G := Registry P
  let C := Cache d
  let R := Row_caiChenAdaptiveExactMissContinuation d
  let CR := prodBitEncoding C R
  let pre : Program _ (List (Fin d)) In R :=
    projectFirst R (Result P)
  let result : Program _ (ResultValue P)
      In (Result P) :=
    projectSecond R (Result P)
  let registry : Program _
      (List (List P.K)) In G :=
    (projectFirst G CR).comp result
  let cacheRow : Program _
      (List (List (List (Fin d))) ×
        List (Fin d)) In CR :=
    (projectSecond G CR).comp result
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (projectFirst C R).comp cacheRow
  let row : Program _ (List (Fin d)) In R :=
    (projectSecond C R).comp cacheRow
  let index : Program _ ℕ In natBitEncoding :=
    (lengthFramedList (F_caiChenAdaptiveExactMissContinuation d)).comp pre
  let inserted : Program _
      (List (List (List (Fin d)))) In C :=
    (insertPhysicalTypeProgram d).comp
      ((index.fanout row).fanout cache)
  exact registry.fanout (inserted.fanout row)

/-- The insertion program records a completed prefix in the registry and cache. -/
@[simp] theorem insertCompletedPrefixProgram_run
    {d : ℕ} (P : Presentation d)
    (pre : List (Fin d))
    (registry : List (List P.K))
    (cache : List (List (List (Fin d))))
    (row : List (Fin d)) :
    (insertCompletedPrefixProgram P).run
      (pre, (registry, (cache, row))) =
      (registry,
        ((insertPhysicalTypeProgram d).run
          ((pre.length, row), cache), row)) := by
  rfl

/-- A source-paid miss continuation from a deeper completion
client. It computes the child closure once, then performs one
physical insertion of the completed parent row. -/
noncomputable def publicAdaptiveExactMissContinuationProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (complete : PublicAdaptiveExactCompletionProgram
      P L) :
    PublicAdaptiveExactCacheMissProgram P L := by
  let In := BranchInput P L
  let R := Row_caiChenAdaptiveExactMissContinuation d
  let pre : Program _ (List (Fin d)) In R :=
    (projectSecond (Frame d) R).comp
      ((projectSecond (Base_caiChenAdaptiveExactMissContinuation P L)
        (prodBitEncoding (Frame d) R)).comp
          ((projectFirst (Request P L) (Cache d)).comp
            ((projectFirst
              (prodBitEncoding (Request P L)
                (Cache d)) (Registry P)).comp
                  (projectFirst (Source P L)
                    (Answer P)))))
  let completed : Program _ (ResultValue P)
      In (Result P) :=
    complete.comp (missCompletionInputProgram P L)
  exact (insertCompletedPrefixProgram P).comp
    (pre.fanout completed)

/-- The miss continuation program completes the missed prefix and records it. -/
@[simp] theorem publicAdaptiveExactMissContinuationProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (complete : PublicAdaptiveExactCompletionProgram
      P L)
    (source :
      (((CheckedRawCSP L × ℕ) ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d)))) ×
        List (List P.K))
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d))))) :
    (publicAdaptiveExactMissContinuationProgram
      P L complete).run (source, answer) =
      let completed := complete.run
        ((source.1.1.1, answer.2.1),
          (source.1.2, source.1.1.2.2))
      (completed.1,
        ((insertPhysicalTypeProgram d).run
          ((source.1.1.2.2.length,
            completed.2.2), completed.2.1),
          completed.2.2)) := by
  rfl

end SymPlGH.Problem.CaiChen
