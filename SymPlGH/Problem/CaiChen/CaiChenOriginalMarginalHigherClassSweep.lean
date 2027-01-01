module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherPacket
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalRayClassFrame
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Source-paid sweep of higher marginal ray classes

The fixed domain has exactly `d` possible numeric class names. One
standard-TM2 sweep retains the certified ray table, ambient support
frame and completed type cache, runs the class-frame program
at each name, and pairs its output with the physical table row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private abbrev OriginalContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  CheckedRawCSP L × ℕ

abbrev State_caiChenOriginalMarginalHigherClassSweep (d : ℕ) :=
  List Unit × List (List (Fin d))
abbrev CaiChenOriginalMarginalHigherClassSweep.Cache (d : ℕ) :=
  List (List (List (Fin d)))
open CaiChenOriginalMarginalHigherClassSweep
abbrev Retained_caiChenOriginalMarginalHigherClassSweep
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  OriginalRaySource P L × (State_caiChenOriginalMarginalHigherClassSweep d × Cache d)
abbrev CaiChenOriginalMarginalHigherClassSweep.ClassEntry
    {d : ℕ} (P : Presentation d) :=
  Fin d × (List P.K × State_caiChenOriginalMarginalHigherClassSweep d)

noncomputable abbrev CaiChenOriginalMarginalHigherClassSweep.StateEncoding (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
noncomputable abbrev CaiChenOriginalMarginalHigherClassSweep.CacheEncoding (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
noncomputable abbrev CaiChenOriginalMarginalHigherClassSweep.RetainedEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (originalRaySourceEncoding P L)
    (prodBitEncoding (StateEncoding d) (CacheEncoding d))
noncomputable abbrev ClassEntryEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (finBitEncoding d)
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (StateEncoding d))

/-- Print one tagged physical vector/class-frame entry while the
source, ambient frame and type cache remain encoded in the input. -/
noncomputable def originalMarginalHigherClassEntryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d) :
    Program
      (Retained_caiChenOriginalMarginalHigherClassSweep P L × Fin d) (ClassEntry P)
      (prodBitEncoding (RetainedEncoding P L)
        (finBitEncoding d))
      (ClassEntryEncoding P) := by
  let C := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let FieldRow := listBitEncoding P.bitEncoding
  let FieldRows := listBitEncoding FieldRow
  let FinEnc := finBitEncoding d
  let R := RetainedEncoding P L
  let In := prodBitEncoding R FinEnc
  let source : Program _ (OriginalRaySource P L)
      In (originalRaySourceEncoding P L) :=
    (projectFirst (originalRaySourceEncoding P L)
      (prodBitEncoding (StateEncoding d)
        (CacheEncoding d))).comp
      (projectFirst R FinEnc)
  let rawTable : Program (OriginalRaySource P L)
      (List (List P.K))
      (originalRaySourceEncoding P L) FieldRows :=
    (projectSecond C FieldRows).restrictInput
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
  let stateCache : Program _ (State_caiChenOriginalMarginalHigherClassSweep d × Cache d) In
      (prodBitEncoding (StateEncoding d)
        (CacheEncoding d)) :=
    (projectSecond (originalRaySourceEncoding P L)
      (prodBitEncoding (StateEncoding d)
        (CacheEncoding d))).comp
      (projectFirst R FinEnc)
  let state : Program _ (State_caiChenOriginalMarginalHigherClassSweep d) In
      (StateEncoding d) :=
    (projectFirst (StateEncoding d)
      (CacheEncoding d)).comp stateCache
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d)))).comp state
  let frame : Program _ (List (List (Fin d))) In
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
    originalMarginalRayClassFullFrameProgram P L scalar
      hscalar fallback operation reset
  exact classId.fanout (vector.fanout
    (markers.fanout frame))

/-- The higher class entry of `classId` consists of `classId`, the ray row of the class (the zero
    row if there is none), the markers and the full ray-class frame of the class. -/
@[simp] theorem originalMarginalHigherClassEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d)
    (source : OriginalRaySource P L)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : Cache d)
    (classId : Fin d) :
    (originalMarginalHigherClassEntryProgram P L scalar
      hscalar fallback operation reset).run
        (((source, ((markers, rows), cache)), classId)) =
      (classId,
        (source.val.2.getD classId.val (List.replicate d 0),
          (markers,
            (originalMarginalRayClassFullFrameProgram P L
              scalar hscalar fallback operation reset).run
                ((source, ((markers, rows), cache)),
                  classId)))) := by
  simp [originalMarginalHigherClassEntryProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    selectFramedListGetD_run]
  rfl

/-- Run the source-paid class-frame printer once for each of the
fixed `d` possible numeric names. -/
noncomputable def originalMarginalHigherClassSweepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d) :
    Program (Retained_caiChenOriginalMarginalHigherClassSweep P L) (List (ClassEntry P))
      (RetainedEncoding P L)
      (listBitEncoding (ClassEntryEncoding P)) := by
  let R := RetainedEncoding P L
  let FinEnc := finBitEncoding d
  let retained : Program _ (Retained_caiChenOriginalMarginalHigherClassSweep P L) R R :=
    Program.identity R
  let names : Program _ (List (Fin d)) R
      (listBitEncoding FinEnc) :=
    constant R (listBitEncoding FinEnc) (List.finRange d)
  exact (retainedWordRow
    (originalMarginalHigherClassEntryProgram P L scalar
      hscalar fallback operation reset)).comp
        (retained.fanout names)

/-- The higher class sweep lists the higher class entries of all `d` classes in order. -/
@[simp] theorem originalMarginalHigherClassSweepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d)
    (retained : Retained_caiChenOriginalMarginalHigherClassSweep P L) :
    (originalMarginalHigherClassSweepProgram P L scalar
      hscalar fallback operation reset).run retained =
      (List.finRange d).map fun classId =>
        (originalMarginalHigherClassEntryProgram P L
          scalar hscalar fallback operation reset).run
            (retained, classId) := by
  simp [originalMarginalHigherClassSweepProgram,
    Program.comp_run, retainedWordRow_run,
    Program.fanout_run]

/-- Drop class tags only after removing empty class frames. The
physical first-row test is costed; each retained state then contains
a supported witness that determines its unique ray label. -/
noncomputable def originalMarginalHigherNonemptyPacketsProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d) :
    Program (Retained_caiChenOriginalMarginalHigherClassSweep P L)
      (List (List P.K × State_caiChenOriginalMarginalHigherClassSweep d))
      (RetainedEncoding P L)
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (StateEncoding d))) := by
  let FinEnc := finBitEncoding d
  let FieldRow := listBitEncoding P.bitEncoding
  let Word := listBitEncoding (finBitEncoding d)
  let Rows := listBitEncoding Word
  let PacketEnc := prodBitEncoding FieldRow
    (StateEncoding d)
  let In := ClassEntryEncoding P
  let packet : Program (ClassEntry P)
      (List P.K × State_caiChenOriginalMarginalHigherClassSweep d) In PacketEnc :=
    projectSecond FinEnc PacketEnc
  let state : Program (ClassEntry P) (State_caiChenOriginalMarginalHigherClassSweep d)
      In (StateEncoding d) :=
    (projectSecond FieldRow (StateEncoding d)).comp packet
  let frameRows : Program (ClassEntry P)
      (List (List (Fin d))) In Rows :=
    (projectSecond (listBitEncoding unitBitEncoding)
      Rows).comp state
  let first : Program (ClassEntry P)
      (Option (List (Fin d))) In
      (optionBitEncoding Word) :=
    (selectOptionalFramedList Word).comp
      ((constant In natBitEncoding 0).fanout frameRows)
  let nonempty : Program (ClassEntry P) Bool
      In boolBitEncoding :=
    (optionIsSome Word).comp first
  exact ((mapFramedList packet).comp
    (filterFramedList nonempty)).comp
      (originalMarginalHigherClassSweepProgram P L scalar
        hscalar fallback operation reset)

/-- The nonempty packets program keeps the nonempty higher packets. -/
@[simp] theorem originalMarginalHigherNonemptyPacketsProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d)
    (retained : Retained_caiChenOriginalMarginalHigherClassSweep P L) :
    (originalMarginalHigherNonemptyPacketsProgram P L
      scalar hscalar fallback operation reset).run retained =
      (((originalMarginalHigherClassSweepProgram P L
        scalar hscalar fallback operation reset).run retained).filter
          fun entry => !entry.2.2.2.isEmpty).map Prod.snd := by
  simp only [originalMarginalHigherNonemptyPacketsProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run]
  congr 1
  apply List.filter_congr
  intro entry _
  simp [Program.comp_run, Program.fanout_run,
    projectSecond_run, constant_run,
    selectOptionalFramedList_run, optionIsSome_run]
  cases entry.2.2.2 <;> rfl

end SymPlGH.Problem.CaiChen
