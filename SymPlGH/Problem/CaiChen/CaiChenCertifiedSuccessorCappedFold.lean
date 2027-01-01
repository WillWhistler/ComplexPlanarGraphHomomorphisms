module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedFold

/-!
# Capped search from a semantic lower-frame certificate

The exact adaptive search reads the checked CSP and its stored packet
stack. The frame certificate below only asserts the semantic facts
about the stack's printed top frame needed by the search and its
original-source bit cap.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A proof-erased packet stack whose literal top packet prints a
certified successor support frame. -/
abbrev CertifiedSourcePaidSuccessorSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :=
  {source : SourcePaidPacketStackSource P L fallback operation //
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord source}

/-- The bit encoding of certified successor sources. -/
noncomputable abbrev certifiedSourcePaidSuccessorSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :=
  BitEncoding.restrict
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord)

/-- Read the actual top packet's lower frame. Its certificate is
erased; the program receives precisely the encoded source stack. -/
noncomputable def certifiedSourcePaidSuccessorFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (splitLocalClassStateEncoding d)) :=
  (sourcePaidBuiltLowerTypeSearchSourceProgram P L fallback
    operation defaultRecord).comp
      (Program.eraseSubtype
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
          operation defaultRecord))

/-- The capped search program computes the source-paid successor frame from a lower-frame
    certificate. -/
@[simp] theorem certifiedSourcePaidSuccessorFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    (certifiedSourcePaidSuccessorFrameProgram P L fallback
      operation defaultRecord).run source =
      (source.val,
        ((sourcePaidStackRawLowerFrameProgram P L fallback
          operation defaultRecord).run source.val.val).2) := by
  rfl

/-- Print the unary state allowance from the original checked CSP
bytes. The polynomial is fixed once the presentation and language
are fixed. -/
noncomputable def certifiedSourcePaidAdaptiveCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      ℕ
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      unaryNatBitEncoding := by
  let Built := certifiedSourcePaidSuccessorSourceEncoding P L
    fallback operation defaultRecord
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let raw : Program _ (SourcePaidPacketStackSource P L fallback
      operation) Built Source :=
    Program.eraseSubtype Source
      (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord)
  let pair : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) Built Pair :=
    (Program.eraseSubtype Pair
      (fun source => IsSourcePaidOriginalMarginalPacketStack P L
        fallback operation source.1 source.2)).comp raw
  let checked : Program _ (CheckedRawCSP L) Built C :=
    (projectFirst C Stack).comp pair
  let sourceBits : Program _ ℕ Built unaryNatBitEncoding :=
    (physicalEncodingSizeUnary C).comp checked
  exact (fixedNaturalPolynomialEval
    (sourcePaidAdaptiveCapPolynomial P L)).comp sourceBits

/-- The adaptive cap is the source-paid cap polynomial evaluated at the encoded size of the checked
    instance. -/
@[simp] theorem certifiedSourcePaidAdaptiveCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    (certifiedSourcePaidAdaptiveCapProgram P L fallback operation
      defaultRecord).run source =
      (sourcePaidAdaptiveCapPolynomial P L).eval
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
  rfl

/-- The complete fixed search program over a semantic frame
certificate. The only runtime input is the checked CSP and packet
stack; the proof does not add encoded advice. -/
noncomputable def certifiedSourcePaidAdaptiveCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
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
  (sourcePaidAdaptivePreparedFoldProgram P L fallback operation
    default capConstant capExponent reset).comp
      ((certifiedSourcePaidAdaptiveCapProgram P L fallback
        operation defaultRecord).fanout
        (certifiedSourcePaidSuccessorFrameProgram P L fallback
          operation defaultRecord))

/-- The capped adaptive fold program runs the prepared fold with the adaptive cap as budget on the
    source-paid successor frame. -/
@[simp] theorem certifiedSourcePaidAdaptiveCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    (certifiedSourcePaidAdaptiveCappedFoldProgram P L fallback
      operation defaultRecord default capConstant capExponent
      reset).run source =
    (sourcePaidAdaptivePreparedFoldProgram P L fallback operation
      default capConstant capExponent reset).run
        ((certifiedSourcePaidAdaptiveCapProgram P L fallback
          operation defaultRecord).run source,
          (certifiedSourcePaidSuccessorFrameProgram P L fallback
            operation defaultRecord).run source) := by
  rfl

/-- Every certified mutable state over the semantic frame fits the
fixed cap computed from the original checked CSP. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_cap
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (certifiedSourcePaidSuccessorFrameProgram P L fallback
          operation defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (source.property.count P L fallback operation
          defaultRecord source.val)
        frame.2.1 frame.2.2 default state) :
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size state ≤
      (certifiedSourcePaidAdaptiveCapProgram P L fallback
        operation defaultRecord).run source := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  rcases state with
    ⟨static, ⟨printed, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  rcases hstate with ⟨hstatic, hOld⟩
  obtain ⟨registry, hsearch, _, _, _, _, hlast⟩ := hOld.2
  obtain ⟨hprinted, hcache, hstack⟩ := hsearch
  dsimp only [Prod.fst, Prod.snd] at hstatic hprinted hcache hstack hlast
  subst static
  subst printed
  have hbound := source.property.state_size_le_source P L
    hfinite fallback operation defaultRecord source.val
    registry stack hstack cache hcache lastRow hlast
  have hcap := sourcePaidAdaptiveOriginalBudget_le_capPolynomial
    P L ((checkedRawCSPBitEncoding L).size source.val.val.1)
  calc
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size
      (frame, (registry.rows.map List.ofFn,
        ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
          simpa only [frame,
            certifiedSourcePaidSuccessorFrameProgram_run,
            Prod.mk.eta] using hbound
    _ ≤ (certifiedSourcePaidAdaptiveCapProgram P L fallback
        operation defaultRecord).run source := by
          rw [certifiedSourcePaidAdaptiveCapProgram_run]
          exact hcap

/-- Every prefix of the actual search schedule preserves certified
state under the semantic lower-frame contract. -/
theorem certifiedSourcePaidAdaptiveStepClient_certified_prefix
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
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (consumed : List Unit) :
    let frame := (certifiedSourcePaidSuccessorFrameProgram P L
      fallback operation defaultRecord).run source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 default
      (stateAfter
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil,
        certifiedSourcePaidSuccessorFrameProgram_run] using
        sourcePaidAdaptiveInitialStateProgram_certified P L
          fallback operation source.val
          (source.property.count P L fallback operation
            defaultRecord source.val) _ source.property.markers _
          default
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      exact source.property.step_certified P L hfinite fallback
        operation hmalTsev hcommon defaultRecord default
        capConstant capExponent hexactRow source.val _ ih

/-- The source-generated unary cap never resets a certified search
prefix. The result equals the literal fold over all physical action
markers. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_exact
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
    let frame := (certifiedSourcePaidSuccessorFrameProgram P L
      fallback operation defaultRecord).run source
    let cap := (certifiedSourcePaidAdaptiveCapProgram P L
      fallback operation defaultRecord).run source
    (certifiedSourcePaidAdaptiveCappedFoldProgram P L fallback
      operation defaultRecord default capConstant capExponent
      reset).run source =
      (cap, foldWords
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame,
          (adaptivePhysicalSearchMarkersProgram
            (sourcePaidPacketStackSourceEncoding P L fallback
              operation) d).run frame)) := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let cap := (certifiedSourcePaidAdaptiveCapProgram P L
    fallback operation defaultRecord).run source
  have hprefix : ∀ consumed remaining,
      (adaptivePhysicalSearchMarkersProgram
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation) d).run frame = consumed ++ remaining →
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation).size
        (stateAfter
          (sourcePaidAdaptiveStepClientProgram P L fallback
            operation default capConstant capExponent).run
          ((sourcePaidAdaptiveInitialStateProgram P L fallback
            operation).run frame) consumed) ≤ cap := by
    intro consumed remaining _
    exact IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_cap
      P L hfinite fallback operation defaultRecord default
      source _
      (certifiedSourcePaidAdaptiveStepClient_certified_prefix
        P L hfinite fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent hexactRow
        source consumed)
  rw [certifiedSourcePaidAdaptiveCappedFoldProgram_run,
    sourcePaidAdaptivePreparedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation) unitBitEncoding
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent)
      reset _ cap _ hprefix

end SymPlGH.Problem.CaiChen
