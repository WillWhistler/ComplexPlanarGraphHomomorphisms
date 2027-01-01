module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepSemantic
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Source-paid occupied class packets at one scalar split

The program drops an empty class frame before erasing its numeric
tag. The first-row test and projection are standard framed-list
programs. Each retained packet is read from the costed tagged sweep.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Filter empty class frames and erase the remaining tags. -/
noncomputable def originalMarginalHigherNonemptyPacketsProgramAt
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
    Program (SplitLocalClassRetained P L scalar)
      (List (List P.K × SplitLocalClassState d))
      (splitLocalClassRetainedEncoding P L scalar)
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (splitLocalClassStateEncoding d))) := by
  let FinEnc := finBitEncoding d
  let FieldRow := listBitEncoding P.bitEncoding
  let Word := listBitEncoding (finBitEncoding d)
  let Rows := listBitEncoding Word
  let PacketEnc := prodBitEncoding FieldRow
    (splitLocalClassStateEncoding d)
  let In := splitLocalClassEntryEncoding P
  let packet : Program (SplitLocalClassEntry P)
      (List P.K × SplitLocalClassState d)
      In PacketEnc :=
    projectSecond FinEnc PacketEnc
  let state : Program (SplitLocalClassEntry P)
      (SplitLocalClassState d)
      In (splitLocalClassStateEncoding d) :=
    (projectSecond FieldRow
      (splitLocalClassStateEncoding d)).comp packet
  let frameRows : Program (SplitLocalClassEntry P)
      (List (List (Fin d))) In Rows :=
    (projectSecond (listBitEncoding unitBitEncoding)
      Rows).comp state
  let first : Program (SplitLocalClassEntry P)
      (Option (List (Fin d))) In
      (optionBitEncoding Word) :=
    (selectOptionalFramedList Word).comp
      ((constant In natBitEncoding 0).fanout frameRows)
  let nonempty : Program (SplitLocalClassEntry P) Bool
      In boolBitEncoding :=
    (optionIsSome Word).comp first
  exact ((mapFramedList packet).comp
    (filterFramedList nonempty)).comp
      (originalMarginalHigherClassSweepProgramAt P L
        scalar fallback operation reset)

/-- The nonempty packets program keeps the occupied class packets at a scalar split. -/
@[simp] theorem originalMarginalHigherNonemptyPacketsProgram_at_run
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
    (originalMarginalHigherNonemptyPacketsProgramAt
      P L scalar fallback operation reset).run retained =
      (((originalMarginalHigherClassSweepProgramAt P L
        scalar fallback operation reset).run retained).filter
          fun entry => !entry.2.2.2.isEmpty).map Prod.snd := by
  simp only [originalMarginalHigherNonemptyPacketsProgramAt,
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
