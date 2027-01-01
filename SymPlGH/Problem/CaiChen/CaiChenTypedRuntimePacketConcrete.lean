module

public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketEvaluator
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorTypedAppendClient
public import SymPlGH.Problem.CaiChen.CaiChenBaseFiniteTypeFirstSuccessor
public import SymPlGH.Problem.CaiChen.CaiChenBaseFixedResets

/-!
# Concrete certified packet grammar

The fixed first-packet printer and certified successor printer
supply the runtime grammar. A checked empty three-variable CSP gives
the selector a fixed certified fallback source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A fixed checked empty three-variable CSP. -/
def certifiedRuntimePacketThreeVariableCode
    {d : ℕ} {K : Type*} (L : WeightedLanguage K d) :
    CheckedRawCSP L :=
  ⟨{variableCount := 3, constraints := []},
    ⟨by intro item h; cases h⟩⟩

/-- A certified root printer and typed append client determine a
grammar with a fixed proof-erased fallback source. -/
noncomputable def typedRuntimePacketGrammarOfRoot
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (root : Program (CheckedRawCSP L)
      (OriginalMarginalPacketStack P L)
      (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L))
    (hroot : ∀ input : CheckedRawCSP L,
      2 ≤ input.val.variableCount →
      IsCertifiedSourcePaidPacketStack P L fallback operation
        defaultRecord input (root.run input) ∧
      (root.run input).length = 1)
    (append : TypedRuntimePacketAppendClient P L fallback
      operation defaultRecord) :
    TypedRuntimePacketGrammar P L fallback operation
      defaultRecord := by
  let code := certifiedRuntimePacketThreeVariableCode L
  have hthree : 2 ≤ code.val.variableCount := by
    simp [code, certifiedRuntimePacketThreeVariableCode]
  have hrootThree := hroot code hthree
  have hpositive : 0 < (root.run code).length := by
    rw [hrootThree.2]
    omega
  have hroom : (root.run code).length + 2 ≤
      code.val.variableCount := by
    rw [hrootThree.2]
    simp [code, certifiedRuntimePacketThreeVariableCode]
  let source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord :=
    ⟨⟨(code, root.run code), hrootThree.1.sourcePaid⟩,
      hrootThree.1.lowerFrame hpositive hroom⟩
  exact ⟨root, hroot, append, source⟩

/-- The concrete first-packet and successor printers form a
certified grammar for a fixed finite-type language. -/
noncomputable def baseTypedRuntimePacketGrammar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    TypedRuntimePacketGrammar P L fallback operation
      defaultRecord :=
  typedRuntimePacketGrammarOfRoot P L fallback operation
    defaultRecord
    (basePacketTotalStackProgram P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent houtput
      rayReset cacheReset classReset)
    (fun input hcount =>
      basePacketTotalStackProgram_certifiedRoot P L certificate
        hfinite fallback operation hmalTsev hcommon tables
        scalarConstant exponent houtput rayReset cacheReset
        classReset defaultRecord input hcount)
    (certifiedSourcePaidSuccessorTypedAppendClient P L
      certificate hfinite fallback operation hmalTsev hcommon
      tables defaultRecord default)

/-- All compile-time resources are selected from the fixed
finite-type language and algebraic presentation. -/
noncomputable def finiteFrameTypedPacketGrammar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d) :
    TypedRuntimePacketGrammar P L fallback
      (baseFiniteFrameOperation P L hfinite)
      (sourcePaidAdaptiveDefaultPacketRecord P L fallback) :=
  baseTypedRuntimePacketGrammar P L
    (L.finite_type_structural_certificate P hfinite) hfinite
    fallback (baseFiniteFrameOperation P L hfinite)
    (baseFiniteFrameOperation_spec P L hfinite).1
    (baseFiniteFrameOperation_spec P L hfinite).2
    (baseFiniteFramePaletteTables P L hfinite)
    (baseTerminalScalarCapConstant P L fallback)
    (baseTerminalScalarCapExponent P L fallback)
    (baseTerminalScalarCaps_outputSize P L fallback)
    (sourcePaidAdaptiveBaseRayReset P L)
    (sourcePaidAdaptiveBaseCacheReset P L fallback)
    (sourcePaidAdaptiveBaseClassReset P L fallback)
    (sourcePaidAdaptiveDefaultPacketRecord P L fallback)
    fallback

/-- A fixed finite-type language with an inhabited domain has a
single standard-TM2 checked-CSP evaluator. -/
noncomputable def finiteFrameCheckedPartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding :=
  (finiteFrameTypedPacketGrammar P L hfinite fallback).partitionProgram

/-- The checked partition program computes the exact partition function. -/
theorem finiteFrameCheckedPartitionProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (input : CheckedRawCSP L) :
    (finiteFrameCheckedPartitionProgram P L hfinite
      fallback).run input = checkedRawCSPPartition L input :=
  (finiteFrameTypedPacketGrammar P L hfinite
    fallback).partitionProgram_exact input

end SymPlGH.Problem.CaiChen
