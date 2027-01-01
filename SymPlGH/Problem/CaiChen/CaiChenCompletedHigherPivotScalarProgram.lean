module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherBaseProgram

/-!
# Higher scalar query from completed encoded state

The checked CSP and suffix are projected from the completed higher
source. The queried prefix and pivot remain public physical inputs.
The fixed higher scalar client is applied at that source's split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The context of a higher scalar query from a completed state. -/
abbrev CompletedHigherRowContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  SplitLocalClassRetained P L scalar × List (Fin d)

/-- The bit encoding of completed higher row contexts. -/
noncomputable abbrev completedHigherRowContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  prodBitEncoding
    (splitLocalClassRetainedEncoding P L scalar)
    (listBitEncoding (finBitEncoding d))

/-- Evaluate the one selected coordinate of a higher marginal using
its encoded completed source and the supplied exact scalar Program. -/
noncomputable def completedHigherPivotScalarProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (CompletedHigherRowContext P L scalar × Fin d)
      P.K
      (prodBitEncoding
        (completedHigherRowContextEncoding P L scalar)
        (finBitEncoding d)) P.bitEncoding := by
  let R := splitLocalClassRetainedEncoding P L scalar
  let A := listBitEncoding (finBitEncoding d)
  let D := finBitEncoding d
  let E := completedHigherRowContextEncoding P L scalar
  let In := prodBitEncoding E D
  let context : Program _ _ In E := projectFirst E D
  let pivot : Program _ _ In D := projectSecond E D
  let retained : Program _ _ In R :=
    (projectFirst R A).comp context
  let pre : Program _ _ In A :=
    (projectSecond R A).comp context
  let base : Program _ _ In
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding) :=
    (completedHigherRetainedBaseProgram P L scalar).comp
      retained
  let originalContext : Program _ _ In
      (originalMarginalRowContextEncoding P L) :=
    base.fanout pre
  exact scalar.comp (originalContext.fanout pivot)

/-- The higher pivot scalar program computes the pivot scalar. -/
@[simp] theorem completedHigherPivotScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (retained : SplitLocalClassRetained P L scalar)
    (pre : List (Fin d)) (pivot : Fin d) :
    (completedHigherPivotScalarProgram P L scalar).run
      ((retained, pre), pivot) =
        scalar.run ((retained.1.val.val.1, pre), pivot) := by
  rfl

end SymPlGH.Problem.CaiChen
