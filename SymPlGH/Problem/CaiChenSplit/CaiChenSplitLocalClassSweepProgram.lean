module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassEntrySemantic
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Tagged sweep of split-certified original-marginal classes

The fixed-domain sweep runs the source-paid class-entry printer once
for each numeric class name. The source certificate has no encoded
payload. The physical table, ambient frame, and cache remain in the
input to every call.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A class state: frame markers and rows. -/
abbrev SplitLocalClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
/-- A class cache: a list of row lists. -/
abbrev SplitLocalClassCache (d : ℕ) :=
  List (List (List (Fin d)))
/-- The retained data of the class sweep. -/
abbrev SplitLocalClassRetained
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  ExactOriginalRaySource P L scalar ×
    (SplitLocalClassState d × SplitLocalClassCache d)
/-- A class entry: a colour, a ray and a class state. -/
abbrev SplitLocalClassEntry
    {d : ℕ} (P : Presentation d) :=
  Fin d × (List P.K × SplitLocalClassState d)

/-- The bit encoding of class states. -/
noncomputable abbrev splitLocalClassStateEncoding
    (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
/-- The bit encoding of class caches. -/
noncomputable abbrev splitLocalClassCacheEncoding
    (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
/-- The bit encoding of the retained sweep data. -/
noncomputable abbrev splitLocalClassRetainedEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  prodBitEncoding
    (exactOriginalRaySourceEncoding P L scalar)
    (prodBitEncoding (splitLocalClassStateEncoding d)
      (splitLocalClassCacheEncoding d))
/-- The bit encoding of class entries. -/
noncomputable abbrev splitLocalClassEntryEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (finBitEncoding d)
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (splitLocalClassStateEncoding d))

/-- Run the tagged one-class program at all `d` numeric names. -/
noncomputable def originalMarginalHigherClassSweepProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (SplitLocalClassRetained P L scalar)
      (List (SplitLocalClassEntry P))
      (splitLocalClassRetainedEncoding P L scalar)
      (listBitEncoding (splitLocalClassEntryEncoding P)) := by
  let R := splitLocalClassRetainedEncoding P L scalar
  let FinEnc := finBitEncoding d
  let retained : Program _ (SplitLocalClassRetained P L scalar)
      R R := Program.identity R
  let names : Program _ (List (Fin d)) R
      (listBitEncoding FinEnc) :=
    constant R (listBitEncoding FinEnc) (List.finRange d)
  exact (retainedWordRow
    (originalMarginalHigherClassEntryProgramAt
      P L scalar fallback operation reset)).comp
        (retained.fanout names)

/-- At a fixed split, the higher class sweep lists the higher class entries of all `d` classes in
    order. -/
@[simp] theorem originalMarginalHigherClassSweepProgram_at_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar) :
    (originalMarginalHigherClassSweepProgramAt
      P L scalar fallback operation reset).run retained =
      (List.finRange d).map fun classId =>
        (originalMarginalHigherClassEntryProgramAt
          P L scalar fallback operation reset).run
            (retained, classId) := by
  simp [originalMarginalHigherClassSweepProgramAt,
    Program.comp_run, retainedWordRow_run,
    Program.fanout_run]

/-- The costed sweep makes exactly `d` tagged class calls. -/
theorem originalMarginalHigherClassSweepProgram_at_length
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar) :
    ((originalMarginalHigherClassSweepProgramAt
      P L scalar fallback operation reset).run retained).length =
        d := by
  rw [originalMarginalHigherClassSweepProgram_at_run]
  simp

end SymPlGH.Problem.CaiChen
