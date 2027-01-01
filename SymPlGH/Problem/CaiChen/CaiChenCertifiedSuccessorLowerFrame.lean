module

public import SymPlGH.Problem.CaiChen.CaiChenBuiltSourcePaidSuccessorSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveOriginalSourceCap

/-!
# Semantic source-paid successor frame

The adaptive successor search uses the lower frame printed from the
stored top packet. Its required resource is the frame's exact base,
width, support coverage and source-relative row count. These
properties can be certified directly by a packet constructor,
independently of which physical constructor printed the packet.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The properties of a source-paid stack's stored lower frame used
by the source-built adaptive successor search. The packet stack and
its proof-erased source-paid predicate remain the runtime input. -/
structure IsCertifiedSourcePaidSuccessorLowerFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation) : Prop where
  nonempty : 0 < source.val.2.length
  room : source.val.2.length + 1 ≤
    source.val.1.val.variableCount
  base :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run source.val).1 =
      (source.val.1, source.val.2.length)
  markers :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run source.val).2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source
  rowsWidth : ∀ row ∈
      ((sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run source.val).2.2,
      row.length = sourcePaidSuccessorPrefixArity P L
        fallback operation source
  frame : MalTsevFrame
    (SourcePaidSuccessorRowSupported P L fallback operation
      source)
    (fun tuple => List.ofFn tuple ∈
      ((sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run source.val).2.2)
  rowsBound :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run source.val).2.2.length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size source.val.1)

/-- The semantic frame's room condition selects the successor
split at its exact original CSP arity. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.count
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source) :
    (sourcePaidSuccessorPrefixArity P L fallback operation
      source + 1) + source.val.2.length =
        source.val.1.val.variableCount := by
  have hroom := hframe.room
  dsimp only [sourcePaidSuccessorPrefixArity,
    originalMarginalPrefixArity]
  omega

/-- The common primitive-positive Mal'tsev operation preserves the
weighted successor support at every semantic frame. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.preserves
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source) :
    PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source) := by
  change PreservesRelation operation
    (OriginalMarginalRowSupported P L
      (source.val.1, source.val.2.length))
  exact originalMarginalRowSupported_preserves_of_commonOperation
    P L operation hcommon
      (source.val.1, source.val.2.length)
      (hframe.count P L fallback operation defaultRecord source)

/-- The concrete source-paid physical step needs only the semantic
lower-frame contract. Literal equality with a particular packet
constructor is not used by the local controller proof. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.step_certified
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
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let lower :=
        (sourcePaidStackRawLowerFrameProgram P L fallback
          operation defaultRecord).run source.val
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source
        (hframe.count P L fallback operation defaultRecord source)
        lower.2.1 lower.2.2 default state) :
    let lower :=
      (sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run source.val
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source
      (hframe.count P L fallback operation defaultRecord source)
      lower.2.1 lower.2.2 default
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation defaultRecord).run source.val
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_certified
    P L hfinite fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source
    (hframe.count P L fallback operation defaultRecord source)
    (hframe.preserves P L fallback operation hcommon
      defaultRecord source)
    lower.2.1 hframe.markers lower.2.2 hframe.rowsWidth
    hframe.frame state hstate

/-- The same semantic frame properties suffice for the original-CSP
bit allowance of every certified mutable adaptive state. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (hframe.count P L fallback operation defaultRecord
          source)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (hframe.count P L fallback operation defaultRecord
          source))
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    let lower := (sourcePaidStackRawLowerFrameProgram P L
      fallback operation defaultRecord).run source.val
    (sourcePaidAdaptivePhysicalFullStateEncoding P L fallback
      operation).size
        ((source, lower.2),
          (registry.rows.map List.ofFn,
            ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.1) := by
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation defaultRecord).run source.val
  exact sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget
    P L hfinite fallback operation source
    (hframe.count P L fallback operation defaultRecord source)
    lower.2.1 hframe.markers lower.2.2 hframe.rowsBound
    (by
      intro row hmem
      rw [hframe.markers]
      exact hframe.rowsWidth row hmem)
    registry stack hstack cache hcache lastRow hlast

/-- Literal source-built packet provenance supplies every semantic
successor-frame property. A stack-aware constructor can instead
establish this same interface directly from its printed packet. -/
theorem builtSourcePaidSuccessorSource_certifiedLowerFrame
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
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev) :
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord source.val := by
  have hnonempty := source.property.2.1
  have hroom := source.property.2.2
  refine ⟨hnonempty, hroom, ?_, ?_, ?_, ?_, ?_⟩
  · exact sourcePaidStackRawLowerFrameProgram_base P L hfinite
      fallback operation hmalTsev defaultRecord source.val.val.1
      source.val.val.2 source.property.1 hnonempty
  · simpa only [builtSourcePaidSuccessorFrameProgram_run] using
      builtSourcePaidSuccessorFrameProgram_markers P L hfinite
        fallback operation hmalTsev defaultRecord source
  · simpa only [builtSourcePaidSuccessorFrameProgram_run] using
      builtSourcePaidSuccessorFrameProgram_rows_width P L
        certificate hfinite fallback operation hmalTsev hcommon
        defaultRecord source
  · simpa only [builtSourcePaidSuccessorFrameProgram_run] using
      builtSourcePaidSuccessorFrameProgram_frame P L certificate
        hfinite fallback operation hmalTsev hcommon defaultRecord
        source
  · exact sourcePaidStackRawLowerFrameProgram_rows_le_source P L
      certificate hfinite fallback operation hmalTsev hcommon
      defaultRecord source.val.val.1 source.val.val.2
      source.property.1 hnonempty hroom

end SymPlGH.Problem.CaiChen
