module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketStatefulSource
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Base of an encoded completed higher split

The source certificate is erased twice: first for a complete ray
table, then for exact scalar coordinates at that table's split.
The checked CSP and suffix remain literal fields of the encoded
physical source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Project the checked CSP and suffix from a split-certified
physical ray source. -/
noncomputable def completedHigherBaseProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (ExactOriginalRaySource P L scalar)
      (CheckedRawCSP L × ℕ)
      (exactOriginalRaySourceEncoding P L scalar)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Reps := listBitEncoding
    (listBitEncoding P.bitEncoding)
  let raw : Program
      (RayClassTableContext P (CheckedRawCSP L × ℕ))
      (CheckedRawCSP L × ℕ)
      (rayClassTableContextEncoding P Base) Base :=
    projectFirst Base Reps
  let complete := raw.restrictInput
    (predicate := IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L))
  exact complete.restrictInput
    (predicate := HasExactOriginalRayScalar P L scalar)

/-- The base program returns the base of the source. -/
@[simp] theorem completedHigherBaseProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : ExactOriginalRaySource P L scalar) :
    (completedHigherBaseProgram P L scalar).run source =
      source.val.val.1 := by
  rfl

/-- Read the same base from the full completed source, support
frame, and cache word used by the stateful packet selector. -/
noncomputable def completedHigherRetainedBaseProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (SplitLocalClassRetained P L scalar)
      (CheckedRawCSP L × ℕ)
      (splitLocalClassRetainedEncoding P L scalar)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding) := by
  let Source := exactOriginalRaySourceEncoding P L scalar
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let source : Program _ _
      (splitLocalClassRetainedEncoding P L scalar) Source :=
    projectFirst Source (prodBitEncoding State Cache)
  exact (completedHigherBaseProgram P L scalar).comp source

/-- The retained base program returns the base of the retained source. -/
@[simp] theorem completedHigherRetainedBaseProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (retained : SplitLocalClassRetained P L scalar) :
    (completedHigherRetainedBaseProgram P L scalar).run
      retained = retained.1.val.val.1 := by
  rfl

end SymPlGH.Problem.CaiChen
