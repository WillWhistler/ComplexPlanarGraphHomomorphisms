module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassFrameSemantic
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalHigherPacket
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# One tagged physical class entry at a certified scalar split

The program prints the class name, its physical table row, the
ambient markers, and a complete frame for that class. The input
still carries the physical table, ambient support frame, and cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev ExactState (d : ℕ) :=
  List Unit × List (List (Fin d))
abbrev ExactCache (d : ℕ) :=
  List (List (List (Fin d)))
abbrev ExactRetained
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  ExactOriginalRaySource P L scalar ×
    (ExactState d × ExactCache d)
abbrev ExactClassEntry
    {d : ℕ} (P : Presentation d) :=
  Fin d × (List P.K × ExactState d)

noncomputable abbrev exactStateEncoding
    (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
noncomputable abbrev exactCacheEncoding
    (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
noncomputable abbrev exactRetainedEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  prodBitEncoding
    (exactOriginalRaySourceEncoding P L scalar)
    (prodBitEncoding (exactStateEncoding d)
      (exactCacheEncoding d))
noncomputable abbrev exactClassEntryEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (finBitEncoding d)
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (exactStateEncoding d))

/-- Print one tagged table vector and its source-paid class frame.
The scalar certificate is erased from the input word. -/
noncomputable def originalMarginalHigherClassEntryProgramAt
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
      (ExactRetained P L scalar × Fin d)
      (ExactClassEntry P)
      (prodBitEncoding
        (exactRetainedEncoding P L scalar)
        (finBitEncoding d))
      (exactClassEntryEncoding P) := by
  let C := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let FieldRow := listBitEncoding P.bitEncoding
  let FieldRows := listBitEncoding FieldRow
  let FinEnc := finBitEncoding d
  let Source := exactOriginalRaySourceEncoding P L scalar
  let R := exactRetainedEncoding P L scalar
  let In := prodBitEncoding R FinEnc
  let source : Program _ (ExactOriginalRaySource P L scalar)
      In Source :=
    (projectFirst Source
      (prodBitEncoding (exactStateEncoding d)
        (exactCacheEncoding d))).comp
      (projectFirst R FinEnc)
  let rawTable : Program (ExactOriginalRaySource P L scalar)
      (List (List P.K)) Source FieldRows :=
    (projectSecond C FieldRows).restrictInput.restrictInput
  let table : Program _ (List (List P.K)) In FieldRows :=
    rawTable.comp source
  let classId : Program _ (Fin d) In FinEnc :=
    projectSecond R FinEnc
  let index : Program _ ℕ In natBitEncoding :=
    (ofFiniteDomain FinEnc natBitEncoding Fin.val).comp
      classId
  let vector : Program _ (List P.K) In FieldRow :=
    (selectFramedListGetD FieldRow
      (List.replicate d 0)).comp (index.fanout table)
  let stateCache : Program _ (ExactState d × ExactCache d) In
      (prodBitEncoding (exactStateEncoding d)
        (exactCacheEncoding d)) :=
    (projectSecond Source
      (prodBitEncoding (exactStateEncoding d)
        (exactCacheEncoding d))).comp
      (projectFirst R FinEnc)
  let state : Program _ (ExactState d) In
      (exactStateEncoding d) :=
    (projectFirst (exactStateEncoding d)
      (exactCacheEncoding d)).comp stateCache
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d)))).comp state
  let frame : Program _ (List (List (Fin d))) In
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
    originalMarginalRayClassFullFrameProgramAt
      P L scalar fallback operation reset
  exact classId.fanout (vector.fanout
    (markers.fanout frame))

/-- The class entry program computes the tagged class entry at a certified scalar split. -/
@[simp] theorem originalMarginalHigherClassEntryProgram_at_run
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
    (source : ExactOriginalRaySource P L scalar)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : ExactCache d)
    (classId : Fin d) :
    (originalMarginalHigherClassEntryProgramAt
      P L scalar fallback operation reset).run
        ((source, ((markers, rows), cache)), classId) =
      (classId,
        (source.val.val.2.getD classId.val
          (List.replicate d 0),
          (markers,
            (originalMarginalRayClassFullFrameProgramAt
              P L scalar fallback operation reset).run
                ((source, ((markers, rows), cache)),
                  classId)))) := by
  simp [originalMarginalHigherClassEntryProgramAt,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    selectFramedListGetD_run]
  rfl

end SymPlGH.Problem.CaiChen
