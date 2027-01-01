module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassFrame
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Tagged source-paid successor class entry

The physical table, ambient frame, and type cache remain in the
input to every class query. The tagged entry stores one table vector
and the newly printed frame for its numeric class.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The retained data of a source-paid successor class entry. -/
abbrev SourcePaidSuccessorClassRetained
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  SourcePaidSuccessorCompleteRayTable P L fallback operation ×
    (SplitLocalClassState d × SplitLocalClassCache d)

/-- The bit encoding of the retained successor class data. -/
noncomputable abbrev sourcePaidSuccessorClassRetainedEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding
    (sourcePaidSuccessorCompleteRayTableEncoding P L
      fallback operation)
    (prodBitEncoding (splitLocalClassStateEncoding d)
      (splitLocalClassCacheEncoding d))

/-- One fixed source-paid class-entry printer. -/
noncomputable def sourcePaidSuccessorClassEntryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d) :
    Program
      (SourcePaidSuccessorClassRetained P L fallback operation ×
        Fin d)
      (SplitLocalClassEntry P)
      (prodBitEncoding
        (sourcePaidSuccessorClassRetainedEncoding P L
          fallback operation)
        (finBitEncoding d))
      (splitLocalClassEntryEncoding P) := by
  let C := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Row := listBitEncoding P.bitEncoding
  let Rows := listBitEncoding Row
  let FinEnc := finBitEncoding d
  let Source := sourcePaidSuccessorCompleteRayTableEncoding
    P L fallback operation
  let R := sourcePaidSuccessorClassRetainedEncoding P L
    fallback operation
  let In := prodBitEncoding R FinEnc
  let source : Program _
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation) In Source :=
    (projectFirst Source
      (prodBitEncoding (splitLocalClassStateEncoding d)
        (splitLocalClassCacheEncoding d))).comp
      (projectFirst R FinEnc)
  let rawTable : Program _ (List (List P.K)) Source Rows :=
    (projectSecond C Rows).restrictInput
  let table : Program _ (List (List P.K)) In Rows :=
    rawTable.comp source
  let classId : Program _ (Fin d) In FinEnc :=
    projectSecond R FinEnc
  let index : Program _ ℕ In natBitEncoding :=
    (ofFiniteDomain FinEnc natBitEncoding Fin.val).comp
      classId
  let vector : Program _ (List P.K) In Row :=
    (selectFramedListGetD Row
      (List.replicate d 0)).comp (index.fanout table)
  let stateCache : Program _
      (SplitLocalClassState d × SplitLocalClassCache d) In
      (prodBitEncoding (splitLocalClassStateEncoding d)
        (splitLocalClassCacheEncoding d)) :=
    (projectSecond Source
      (prodBitEncoding (splitLocalClassStateEncoding d)
        (splitLocalClassCacheEncoding d))).comp
      (projectFirst R FinEnc)
  let state : Program _ (SplitLocalClassState d) In
      (splitLocalClassStateEncoding d) :=
    (projectFirst (splitLocalClassStateEncoding d)
      (splitLocalClassCacheEncoding d)).comp stateCache
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d)))).comp state
  let frame : Program _ (List (List (Fin d))) In
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
    sourcePaidSuccessorClassFrameProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset
  exact classId.fanout (vector.fanout
    (markers.fanout frame))

/-- The successor class entry of `classId` consists of `classId`, the table row of the class (the
    zero row if there is none), the markers and the successor class frame of the class. -/
@[simp] theorem sourcePaidSuccessorClassEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : SplitLocalClassCache d)
    (classId : Fin d) :
    (sourcePaidSuccessorClassEntryProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset).run
        ((table, ((markers, rows), cache)), classId) =
      (classId,
        (table.val.2.getD classId.val
          (List.replicate d 0),
          (markers,
            (sourcePaidSuccessorClassFrameProgram P L
              fallback operation default capConstant
              capExponent hexactRow reset).run
                ((table, ((markers, rows), cache)),
                  classId)))) := by
  simp [sourcePaidSuccessorClassEntryProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    selectFramedListGetD_run]
  rfl

end SymPlGH.Problem.CaiChen
