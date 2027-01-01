module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRootFold
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFixedReset

/-!
# Complete successor ray table from a semantic lower frame

An exact certified search terminates at its weighted root. Its
printed registry is therefore a complete table of nonzero
successor row rays. The fixed version chooses the exact row caps
and overflow reset once for the language.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The certified capped fold produces a complete ray class table. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_completeTable
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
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
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgram P L
          fallback operation defaultRecord default capConstant
          capExponent reset).run source).2.2.1) := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let final := foldWords
    (sourcePaidAdaptiveStepClientProgram P L fallback
      operation default capConstant capExponent).run
    (initial, actions)
  have hroot : IsExactSourcePaidAdaptiveRootOutput P L
      fallback operation source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 final := by
    simpa only [frame, initial, actions, final,
      foldWords_eq_stateAfter] using
      certifiedSourcePaidAdaptiveStepClient_rootExact_prefix
        P L hfinite fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent hexactRow
        source actions
  have hdone : final.2.2.1.1 = [] := by
    simpa only [frame, initial, actions, final] using
      certifiedSourcePaidAdaptiveStepClient_complete P L hfinite
        fallback operation hmalTsev hcommon defaultRecord
        default capConstant capExponent hexactRow source
  have htable :=
    hroot.complete_table P L hfinite fallback operation
      source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 final hdone
  have hexact := certifiedSourcePaidAdaptiveCappedFoldProgram_exact
    P L hfinite fallback operation hmalTsev hcommon
    defaultRecord default capConstant capExponent hexactRow reset
    source
  rw [hexact]
  exact htable

/-- One fixed capped successor search on the semantic lower-frame
input. Its runtime bytes are the checked CSP and packet stack. -/
noncomputable def certifiedSourcePaidAdaptiveCappedFoldProgramFixed
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (cappedThreadStateEncoding
        (sourcePaidAdaptiveControllerStateEncoding P L
          fallback operation)) :=
  certifiedSourcePaidAdaptiveCappedFoldProgram P L fallback
    operation defaultRecord default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (sourcePaidAdaptiveFixedReset P L fallback operation)

/-- The fixed capped search prints a complete successor ray table
from any semantically certified lower frame. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_fixed_completeTable
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgramFixed P L
          fallback operation defaultRecord default).run
            source).2.2.1) := by
  exact certifiedSourcePaidAdaptiveCappedFoldProgram_completeTable
    P L hfinite fallback operation hmalTsev hcommon defaultRecord
    default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (fun source pre hcount =>
      sourcePaidAdaptiveFixedRowCaps_exact P L fallback operation
        source pre hcount)
    (sourcePaidAdaptiveFixedReset P L fallback operation) source

end SymPlGH.Problem.CaiChen
