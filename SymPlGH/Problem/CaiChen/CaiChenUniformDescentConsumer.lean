module

public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentSourcePaidFold

/-!
# Fixed-client consumer for one certified physical descent

The lower scalar program supplies its own uniform output-size
coefficients. A retained descent with the stated lower positive
arity and class-preservation resources becomes one proof-erased
runtime entry for the homogeneous packet-stack controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Assemble the homogeneous controller setup from two
row-scalar clients and fixed structural resources. The lower
client's bundled output-size theorem chooses its coefficients. -/
noncomputable def uniformSourceBuiltPacketDescentSetupOfClients
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hmalTsev : IsMalTsev operation)
    (higherReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L lowerScalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L lowerScalar)) d) :
    UniformSourceBuiltPacketDescentSetup P L fallback
      operation := by
  let constant := Classical.choose lowerScalar.outputSize
  let exponent :=
    Classical.choose
      (Classical.choose_spec lowerScalar.outputSize)
  have houtput :=
    Classical.choose_spec
      (Classical.choose_spec lowerScalar.outputSize)
  exact {
    certificate := certificate
    finiteFrame := hfinite
    higherScalar := higherScalar
    lowerScalar := lowerScalar
    malTsev := hmalTsev
    higherReset := higherReset
    scalarConstant := constant
    scalarExponent := exponent
    lowerOutputSize := houtput
    rayReset := rayReset
    cacheReset := cacheReset
    classReset := classReset
  }

/-- The descent setup built from the clients has the given higher scalar program as its higher
    scalar. -/
@[simp] theorem uniformSourceBuiltPacketDescentSetupOfClients_higherScalar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hmalTsev : IsMalTsev operation)
    (higherReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L lowerScalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L lowerScalar)) d) :
    (uniformSourceBuiltPacketDescentSetupOfClients P L
      fallback operation certificate hfinite higherScalar
      lowerScalar hmalTsev higherReset rayReset cacheReset
      classReset).higherScalar = higherScalar := by
  rfl

/-- The descent setup built from the clients has the given lower scalar program as its lower
    scalar. -/
@[simp] theorem uniformSourceBuiltPacketDescentSetupOfClients_lowerScalar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hmalTsev : IsMalTsev operation)
    (higherReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L lowerScalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L lowerScalar)) d) :
    (uniformSourceBuiltPacketDescentSetupOfClients P L
      fallback operation certificate hfinite higherScalar
      lowerScalar hmalTsev higherReset rayReset cacheReset
      classReset).lowerScalar = lowerScalar := by
  rfl

/-- Package one certified descent as a homogeneous runtime entry.
Its encoded word is just the retained physical source word. -/
def UniformSourceBuiltPacketDescentSetup.entryOfCertified
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation)
    (retained : {retained :
      SplitLocalClassRetained P L setup.higherScalar //
      IsValidCompletedRecordDescentAt P L
        setup.higherScalar setup.lowerScalar fallback
          operation retained})
    (hpositive : 0 < originalMarginalPrefixArity P L
      ((completedRecordLowerPhysicalSourceProgram P L
        setup.certificate setup.higherScalar
        setup.lowerScalar fallback operation setup.malTsev
        setup.higherReset).run retained).val.1)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L
          setup.lowerScalar fallback
          ((certifiedPhysicalRayTableSourceProgramAt P L
            setup.finiteFrame fallback operation
            setup.malTsev setup.lowerScalar
            setup.scalarConstant setup.scalarExponent
            setup.lowerOutputSize setup.rayReset).run
              ((completedRecordLowerPhysicalSourceProgram
                P L setup.certificate setup.higherScalar
                setup.lowerScalar fallback operation
                setup.malTsev setup.higherReset).run
                  retained)).val classId)) :
    UniformSourceBuiltPacketDescentEntry setup :=
  ⟨retained, ⟨hpositive, hpreservesClass⟩⟩

/-- The entry of a certified retained source is that source. -/
@[simp] theorem UniformSourceBuiltPacketDescentSetup.entryOfCertified_val
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    (setup : UniformSourceBuiltPacketDescentSetup P L
      fallback operation)
    (retained : {retained :
      SplitLocalClassRetained P L setup.higherScalar //
      IsValidCompletedRecordDescentAt P L
        setup.higherScalar setup.lowerScalar fallback
          operation retained})
    (hpositive : 0 < originalMarginalPrefixArity P L
      ((completedRecordLowerPhysicalSourceProgram P L
        setup.certificate setup.higherScalar
        setup.lowerScalar fallback operation setup.malTsev
        setup.higherReset).run retained).val.1)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L
          setup.lowerScalar fallback
          ((certifiedPhysicalRayTableSourceProgramAt P L
            setup.finiteFrame fallback operation
            setup.malTsev setup.lowerScalar
            setup.scalarConstant setup.scalarExponent
            setup.lowerOutputSize setup.rayReset).run
              ((completedRecordLowerPhysicalSourceProgram
                P L setup.certificate setup.higherScalar
                setup.lowerScalar fallback operation
                setup.malTsev setup.higherReset).run
                  retained)).val classId)) :
    (setup.entryOfCertified retained hpositive
      hpreservesClass).val = retained :=
  rfl

end SymPlGH.Problem.CaiChen
