module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBasePacketSourcePaid
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenance
public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedTerminalCaps
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassFixedReset

/-!
# Fixed class-search reset under paper BO

A three-variable empty CSP gives a source-built suffix-zero packet
and a nonterminal successor split. Its completed ray table is a
fixed payload for the class-frame controller's overflow branch.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

def paperBOThreeVariableBaseInput
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) : BasePacketInput L :=
  ⟨(sourcePaidSuccessorThreeVariableInput L).val, by
    have h := (sourcePaidSuccessorThreeVariableInput L).property
    exact le_trans (by decide : 2 ≤ 3) h⟩

/-- The reset source of the successor class search. -/
noncomputable def paperBOBuiltSourcePaidSuccessorResetSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation) :
    PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
      operation hmalTsev := by
  let input := paperBOThreeVariableBaseInput L
  let stack :=
    (basePacketStackProgramOfPaperBO P L hBO fallback operation
      hmalTsev tables
      (baseTerminalScalarCapConstant P L fallback)
      (baseTerminalScalarCapExponent P L fallback)
      (baseTerminalScalarCaps_outputSize P L fallback)
      (sourcePaidAdaptiveBaseRayReset P L)
      (sourcePaidAdaptiveBaseCacheReset P L fallback)
      (sourcePaidAdaptiveBaseClassReset P L fallback)).run input
  have hpaid : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input.val stack := by
    exact basePacketStackProgram_sourcePaid_of_paperBO P L hBO
      fallback operation hmalTsev hcommon tables
      (baseTerminalScalarCapConstant P L fallback)
      (baseTerminalScalarCapExponent P L fallback)
      (baseTerminalScalarCaps_outputSize P L fallback)
      (sourcePaidAdaptiveBaseRayReset P L)
      (sourcePaidAdaptiveBaseCacheReset P L fallback)
      (sourcePaidAdaptiveBaseClassReset P L fallback) input
  have hbuilt : IsPaperBOSourceBuiltPacketStack P L hBO
      fallback operation hmalTsev input.val stack := by
    exact basePacketStackProgram_of_paperBO_sourceBuilt P L hBO
      fallback operation hmalTsev tables
      (baseTerminalScalarCapConstant P L fallback)
      (baseTerminalScalarCapExponent P L fallback)
      (baseTerminalScalarCaps_outputSize P L fallback)
      (sourcePaidAdaptiveBaseRayReset P L)
      (sourcePaidAdaptiveBaseCacheReset P L fallback)
      (sourcePaidAdaptiveBaseClassReset P L fallback) input
  have hlen : stack.length = 1 := by
    simp only [stack, basePacketStackProgram_of_paperBO_run,
      List.length_singleton]
  refine ⟨⟨(input.val, stack), hpaid⟩, ?_⟩
  refine ⟨hbuilt, ?_, ?_⟩
  · change 0 < stack.length
    omega
  · have hinput : input.val.val.variableCount = 3 := rfl
    change stack.length + 1 ≤ input.val.val.variableCount
    omega

/-- The class table of the successor search with a fixed reset. -/
noncomputable def paperBOBuiltSourcePaidSuccessorClassResetTable
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    SourcePaidSuccessorCompleteRayTable P L fallback operation :=
  (paperBOBuiltSourcePaidSuccessorRayTableProgram P L hBO
    fallback operation hmalTsev hcommon defaultRecord default).run
      (paperBOBuiltSourcePaidSuccessorResetSource P L hBO
        fallback operation hmalTsev hcommon tables)

/-- The successor class search with a fixed reset. -/
noncomputable def paperBOBuiltSourcePaidSuccessorClassFixedReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d :=
  (((paperBOBuiltSourcePaidSuccessorClassResetTable P L hBO
        fallback operation hmalTsev hcommon tables defaultRecord
        default, []), ([], [])),
    (([], []), []))

/-- The successor cache with a fixed reset. -/
noncomputable def paperBOBuiltSourcePaidSuccessorCacheFixedReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    PhysicalTypeSearchFullState
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation) d :=
  ((paperBOBuiltSourcePaidSuccessorClassResetTable P L hBO
      fallback operation hmalTsev hcommon tables defaultRecord
        default, ([], [])),
    (([], []), []))

end SymPlGH.Problem.CaiChen
