module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedRootPacket
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorTypedAppendClient
public import SymPlGH.Problem.CaiChen.CaiChenStructuralConditions

/-!
# Paper-BO typed packet runtime

The certified root and successor printers form one typed grammar.
Its costed fold builds the final exact packet stack and evaluates
the checked CSP partition function.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The typed runtime packet grammar under the paper's purified BO hypothesis. -/
noncomputable def paperBOTypedRuntimePacketGrammar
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
    TypedRuntimePacketGrammar P L fallback operation
      defaultRecord :=
  typedRuntimePacketGrammarOfRoot P L fallback operation
    defaultRecord
    (paperBOCertifiedRootPacketProgram P L hBO fallback
      operation hmalTsev tables)
    (paperBOCertifiedRootPacketProgram_certified P L hBO fallback
      operation hmalTsev hcommon tables defaultRecord)
    (certifiedSourcePaidSuccessorTypedAppendClientOfPaperBO
      P L hBO fallback operation hmalTsev hcommon tables
      defaultRecord default)

/-- The program checking the type partition under the paper's purified BO hypothesis. -/
noncomputable def paperBOCheckedPartitionProgram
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
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding :=
  (paperBOTypedRuntimePacketGrammar P L hBO fallback operation
    hmalTsev hcommon tables defaultRecord default).partitionProgram

/-- Under block orthogonality the checked partition program computes the partition function. -/
theorem paperBOCheckedPartitionProgram_exact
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
    (default : Fin d)
    (input : CheckedRawCSP L) :
    (paperBOCheckedPartitionProgram P L hBO fallback operation
      hmalTsev hcommon tables defaultRecord default).run input =
        checkedRawCSPPartition L input :=
  (paperBOTypedRuntimePacketGrammar P L hBO fallback operation
    hmalTsev hcommon tables defaultRecord default).partitionProgram_exact input

/-- Paper BO supplies all fixed support tables and a common
Mal'tsev operation needed by the checked-CSP evaluator. -/
theorem HasPaperPurifiedBO.exists_checkedPartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d) :
    ∃ program : Program (CheckedRawCSP L) P.K
        (checkedRawCSPBitEncoding L) P.bitEncoding,
      ∀ input : CheckedRawCSP L,
        program.run input = checkedRawCSPPartition L input := by
  obtain ⟨operation, hmalTsev, hcommon⟩ :=
    hBO.commonMalTsev P L
  let tables : MalTsevPaletteTables L operation := {
    table := L.fixedSupportTable P
    correct := L.mem_fixedSupportTable_iff P
    preserves := L.fixedSupportTable_preserved
      P operation hcommon }
  let defaultRecord := sourcePaidAdaptiveDefaultPacketRecord
    P L fallback
  exact ⟨paperBOCheckedPartitionProgram P L hBO fallback
      operation hmalTsev hcommon tables defaultRecord fallback,
    paperBOCheckedPartitionProgram_exact P L hBO fallback
      operation hmalTsev hcommon tables defaultRecord fallback⟩

/-- The checked raw CSP partition function `checkedRawCSPPartition L` runs in polynomial time. -/
theorem HasPaperPurifiedBO.checkedPartition_polytime
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d) :
    PolytimeComputable (checkedRawCSPBitEncoding L)
      P.bitEncoding (checkedRawCSPPartition L) := by
  obtain ⟨program, hexact⟩ :=
    HasPaperPurifiedBO.exists_checkedPartitionProgram
      P L hBO fallback
  have hfun : program.run = checkedRawCSPPartition L :=
    funext hexact
  rw [← hfun]
  exact program.polytime

/-- The checked raw CSP partition function `checkedRawCSPPartition L` runs in polynomial time. -/
theorem CaiChenStructuralConditions.checkedPartition_polytime
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (conditions : CaiChenStructuralConditions P L)
    (fallback : Fin d) :
    PolytimeComputable (checkedRawCSPBitEncoding L)
      P.bitEncoding (checkedRawCSPPartition L) :=
  HasPaperPurifiedBO.checkedPartition_polytime P L
    conditions.blockOrthogonal fallback

end SymPlGH.Problem.CaiChen
