module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltLocalCertificate

/-!
# Complete source-built successor ray table

The actual capped Program prints a complete weighted-ray table under
one-step exact-root preservation. The packet stack,
lower frame, action schedule, state cap, and literal physical actions
are constructed from the checked CSP and source-built packets.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The fixed coefficient chosen for the exact source-paid row
printer. It depends only on the presentation and finite language. -/
noncomputable def sourcePaidAdaptiveFixedRowCapConstant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) : ℕ :=
  Classical.choose
    (exists_sourcePaidSuccessorRowProgram_exact P L fallback
      operation)

/-- The corresponding fixed exponent for that row printer. -/
noncomputable def sourcePaidAdaptiveFixedRowCapExponent
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) : ℕ :=
  Classical.choose (Classical.choose_spec
    (exists_sourcePaidSuccessorRowProgram_exact P L fallback
      operation))

/-- The chosen coefficients make the one fixed successor-row
Program exact at every valid source-paid packet-stack split. -/
theorem sourcePaidAdaptiveFixedRowCaps_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (pre : List (Fin d))
    (hcount : (pre.length + 1) + source.val.2.length =
      source.val.1.val.variableCount) :
    (sourcePaidSuccessorRowProgram P L fallback operation
      (sourcePaidAdaptiveFixedRowCapConstant P L fallback
        operation)
      (sourcePaidAdaptiveFixedRowCapExponent P L fallback
        operation)).run (source, pre) =
      List.ofFn (fun colour : Fin d =>
        suffixMarginal (rawListWeight L source.val.1)
          source.val.2.length (pre ++ [colour])) := by
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_sourcePaidSuccessorRowProgram_exact P L fallback
      operation))) source pre hcount

/-- The source-built fixed successor controller returns the full
weighted-ray table under an explicit one-step root premise. The
exact row printer is the checked fixed-field machine. -/
theorem builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable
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
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state)) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
          fallback operation hmalTsev defaultRecord default
          capConstant capExponent reset).run source).2.2.1) := by
  exact sourcePaidAdaptiveSourceCappedFoldProgram_completeTable
    P L certificate hfinite fallback operation hmalTsev
    hcommon defaultRecord default capConstant capExponent reset
    source
    (builtSourcePaidAdaptiveLocalCertificate_of_rootPreservation
      P L certificate hfinite fallback operation hmalTsev
      hcommon defaultRecord default capConstant capExponent
      hexactRow source hrootStep)

/-- The fixed cap coefficients are chosen once for the language,
and the resulting costed Program returns the complete successor
ray table under one-step exact-root preservation. -/
theorem builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable_fixedCaps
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default
          (sourcePaidAdaptiveFixedRowCapConstant P L fallback
            operation)
          (sourcePaidAdaptiveFixedRowCapExponent P L fallback
            operation)).run state)) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
          fallback operation hmalTsev defaultRecord default
          (sourcePaidAdaptiveFixedRowCapConstant P L fallback
            operation)
          (sourcePaidAdaptiveFixedRowCapExponent P L fallback
            operation) reset).run source).2.2.1) := by
  exact builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable
    P L certificate hfinite fallback operation hmalTsev
    hcommon defaultRecord default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (fun source pre hcount =>
      sourcePaidAdaptiveFixedRowCaps_exact P L fallback
        operation source pre hcount)
    reset source hrootStep

end SymPlGH.Problem.CaiChen
