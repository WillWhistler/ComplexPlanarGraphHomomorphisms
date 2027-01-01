module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBuiltCertifiedLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBasePacketSourcePaid
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenance
public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedResets
public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedTerminalCaps
public import SymPlGH.Problem.CaiChen.CaiChenBasePacketTotalInput
public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketConcrete

/-!
# Certified paper-BO root packet

The checked CSP is the only runtime input. The root printer first
totalizes its two-variable precondition, prints the suffix-zero packet,
and certifies its stored lower frame whenever another split is needed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The program printing the certified root packet under the paper's purified BO hypothesis. -/
noncomputable def paperBOCertifiedRootPacketProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation) :
    Program (CheckedRawCSP L)
      (OriginalMarginalPacketStack P L)
      (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L) :=
  (basePacketStackProgramOfPaperBO P L hBO fallback operation
    hmalTsev tables
    (baseTerminalScalarCapConstant P L fallback)
    (baseTerminalScalarCapExponent P L fallback)
    (baseTerminalScalarCaps_outputSize P L fallback)
    (sourcePaidAdaptiveBaseRayReset P L)
    (sourcePaidAdaptiveBaseCacheReset P L fallback)
    (sourcePaidAdaptiveBaseClassReset P L fallback)).comp
      (basePacketInputTotalizerProgram L)

/-- Under block orthogonality, the root packet program produces a certified packet. -/
theorem paperBOCertifiedRootPacketProgram_certified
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
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    let root := (paperBOCertifiedRootPacketProgram P L hBO
      fallback operation hmalTsev tables).run input
    IsCertifiedSourcePaidPacketStack P L fallback operation
      defaultRecord input root ∧ root.length = 1 := by
  let base := (basePacketInputTotalizerProgram L).run input
  let root := (paperBOCertifiedRootPacketProgram P L hBO
    fallback operation hmalTsev tables).run input
  have hbase : base.val = input :=
    basePacketInputTotalizerProgram_of_two_le L input hcount
  have hroot : root =
      (basePacketStackProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables
        (baseTerminalScalarCapConstant P L fallback)
        (baseTerminalScalarCapExponent P L fallback)
        (baseTerminalScalarCaps_outputSize P L fallback)
        (sourcePaidAdaptiveBaseRayReset P L)
        (sourcePaidAdaptiveBaseCacheReset P L fallback)
        (sourcePaidAdaptiveBaseClassReset P L fallback)).run base := rfl
  have hpaid : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input root := by
    rw [hroot, ← hbase]
    exact basePacketStackProgram_sourcePaid_of_paperBO P L hBO
      fallback operation hmalTsev hcommon tables
      (baseTerminalScalarCapConstant P L fallback)
      (baseTerminalScalarCapExponent P L fallback)
      (baseTerminalScalarCaps_outputSize P L fallback)
      (sourcePaidAdaptiveBaseRayReset P L)
      (sourcePaidAdaptiveBaseCacheReset P L fallback)
      (sourcePaidAdaptiveBaseClassReset P L fallback) base
  have hbuilt : IsPaperBOSourceBuiltPacketStack P L hBO
      fallback operation hmalTsev input root := by
    rw [hroot, ← hbase]
    exact basePacketStackProgram_of_paperBO_sourceBuilt P L
      hBO fallback operation hmalTsev tables
      (baseTerminalScalarCapConstant P L fallback)
      (baseTerminalScalarCapExponent P L fallback)
      (baseTerminalScalarCaps_outputSize P L fallback)
      (sourcePaidAdaptiveBaseRayReset P L)
      (sourcePaidAdaptiveBaseCacheReset P L fallback)
      (sourcePaidAdaptiveBaseClassReset P L fallback) base
  have hlen : root.length = 1 := by
    rw [hroot, basePacketStackProgram_of_paperBO_run]
    rfl
  refine ⟨⟨hpaid, ?_⟩, hlen⟩
  intro hpositive hroom
  change root.length + 2 ≤ input.val.variableCount at hroom
  let source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev :=
    ⟨⟨(input, root), hpaid⟩, hbuilt, hpositive, by
      change root.length + 1 ≤ input.val.variableCount
      omega⟩
  exact paperBOBuiltSourcePaidSuccessorSource_certifiedLowerFrame
    P L hBO fallback operation hmalTsev hcommon
    defaultRecord source

end SymPlGH.Problem.CaiChen
