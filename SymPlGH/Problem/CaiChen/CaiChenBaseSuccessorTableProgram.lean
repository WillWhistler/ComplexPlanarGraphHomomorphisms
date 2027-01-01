module

public import SymPlGH.Problem.CaiChen.CaiChenBaseBuiltSuccessorSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltCompleteTable

/-!
# Public first-successor ray-table program

The root packet is printed from a bare checked CSP with at least
three variables, then the source-paid adaptive search runs at its
first nonterminal successor split. This is one fixed standard-TM2
program. The exactness theorem uses the certified source-built
successor search.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

set_option maxRecDepth 4096

/-- Build the first source-built packet and print its complete
physical ray registry through the fixed capped search. The output
retains the proof-erased source so the table has an exact semantic
split, while the runtime input is only the checked CSP. -/
noncomputable def baseSuccessorTableProgram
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
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    Program (BaseBuiltSuccessorInput L)
      (SourcePaidPacketStackSource P L fallback operation ×
        List (List P.K))
      (baseBuiltSuccessorInputEncoding L)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (listBitEncoding (listBitEncoding P.bitEncoding))) := by
  let In := baseBuiltSuccessorInputEncoding L
  let Built := builtSourcePaidSuccessorSourceEncoding P L
    hfinite fallback operation hmalTsev
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let Registry := listBitEncoding
    (listBitEncoding P.bitEncoding)
  let State := sourcePaidAdaptiveControllerStateEncoding P L
    fallback operation
  let Frame := splitLocalClassStateEncoding d
  let Static := prodBitEncoding Source Frame
  let Physical := adaptivePhysicalSearchStateEncoding P
  let base : Program _
      (BuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev) In Built :=
    baseBuiltSuccessorSourceProgram P L certificate hfinite
      fallback operation hmalTsev hcommon tables
      scalarConstant exponent houtput rayReset cacheReset
      classReset
  let source : Program _
      (SourcePaidPacketStackSource P L fallback operation)
      In Source :=
    (Program.eraseSubtype Source
      (IsBuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev)).comp base
  let folded : Program _
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      In (cappedThreadStateEncoding State) :=
    (sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
      fallback operation hmalTsev defaultRecord default
      capConstant capExponent reset).comp base
  let state : Program _
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In State :=
    (projectSecond unaryNatBitEncoding State).comp folded
  let mutable : Program _ (AdaptivePhysicalSearchState P)
      In Physical :=
    (projectSecond Static Physical).comp state
  let registry : Program _ (List (List P.K)) In Registry :=
    (projectFirst Registry
      (physicalTypeSearchStateEncoding d)).comp mutable
  exact source.fanout registry

/-- The base successor table program computes the successor table. -/
@[simp] theorem baseSuccessorTableProgram_run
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
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (input : BaseBuiltSuccessorInput L) :
    let source := (baseBuiltSuccessorSourceProgram P L
      certificate hfinite fallback operation hmalTsev
      hcommon tables scalarConstant exponent houtput
      rayReset cacheReset classReset).run input
    (baseSuccessorTableProgram P L certificate hfinite
      fallback operation hmalTsev hcommon tables
      scalarConstant exponent houtput rayReset cacheReset
      classReset defaultRecord default capConstant
      capExponent reset).run input =
      (source.val,
        ((sourcePaidAdaptiveSourceCappedFoldProgram P L
          hfinite fallback operation hmalTsev defaultRecord
          default capConstant capExponent reset).run
            source).2.2.1) := by
  rfl

/-- The fixed capped public program prints a complete weighted-ray
table at suffix one, on every checked CSP with at least three
variables. No packet stack, frame, registry, or scalar program is
provided as runtime input. -/
theorem baseSuccessorTableProgram_completeTable_exact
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
    (default : Fin d)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (input : BaseBuiltSuccessorInput L) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      ((baseSuccessorTableProgram P L certificate hfinite
        fallback operation hmalTsev hcommon tables
        scalarConstant exponent houtput rayReset cacheReset
        classReset defaultRecord default
        (sourcePaidAdaptiveFixedRowCapConstant P L fallback
          operation)
        (sourcePaidAdaptiveFixedRowCapExponent P L fallback
          operation) reset).run input) := by
  let source := (baseBuiltSuccessorSourceProgram P L certificate
    hfinite fallback operation hmalTsev hcommon tables
    scalarConstant exponent houtput rayReset cacheReset
    classReset).run input
  rw [baseSuccessorTableProgram_run]
  exact builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable_exact
    P L certificate hfinite fallback operation hmalTsev
    hcommon defaultRecord default reset source

end SymPlGH.Problem.CaiChen
