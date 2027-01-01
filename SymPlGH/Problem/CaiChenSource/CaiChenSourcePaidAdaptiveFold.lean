module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalStep
public import SymPlGH.Problem.CaiChen.CaiChenBuiltSourcePaidSuccessorSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveOriginalSourceCap
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltAdaptiveOriginalSourceCap
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSearchMarkers
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeInitialState
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Source-paid adaptive successor fold

The top packet prints the lower support frame, and a fixed-domain
marker program pays for the number of physical search actions. A
fixed polynomial of the original checked CSP size supplies a unary
state cap. No runtime scalar Program or packet-stack code is chosen
inside this machine.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev CaiChenSourcePaidAdaptiveFold.Static {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  prodBitEncoding
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
    (splitLocalClassStateEncoding d)
open CaiChenSourcePaidAdaptiveFold
noncomputable abbrev CaiChenSourcePaidAdaptiveFold.Full {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  sourcePaidAdaptiveControllerStateEncoding P L fallback operation
noncomputable abbrev CaiChenSourcePaidAdaptiveFold.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)

/-- Attach an empty ray registry and a physical root to a source-paid
frame. The root is absent when the physical frame has no rows. -/
noncomputable def sourcePaidAdaptiveInitialStateProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d)
      (SourcePaidAdaptivePhysicalFullState P L fallback operation)
      (Static P L fallback operation)
      (Full P L fallback operation) := by
  let In := Static P L fallback operation
  let S := physicalTypeSearchStateEncoding d
  let G := Registry P
  let ordinary : Program _
      ((SourcePaidPacketStackSource P L fallback operation ×
          SplitLocalClassState d) × PhysicalTypeSearchState d)
      In (prodBitEncoding In S) :=
    physicalTypeInitialStateProgram
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) d
  let physical : Program _ (PhysicalTypeSearchState d)
      In S :=
    (projectSecond In S).comp ordinary
  let emptyRegistry : Program _ (List (List P.K)) In G :=
    constant In G []
  exact (Program.identity In).fanout
    (emptyRegistry.fanout physical)

/-- The initial state of the source-paid adaptive fold has an empty ray registry, a stack holding
    the root frame when there is at least one row (and empty otherwise), the empty type cache with
    one level per marker, and an empty last row. -/
@[simp] theorem sourcePaidAdaptiveInitialStateProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (sourcePaidAdaptiveInitialStateProgram P L fallback
      operation).run (source, (markers, rows)) =
      ((source, (markers, rows)),
        ([],
          (((if rows.head?.isSome then
              [physicalTypeRootFrame d] else []),
            emptyPhysicalTypeCache d markers.length),
            []))) := by
  simp [sourcePaidAdaptiveInitialStateProgram]

/-- One unit-marker client for the concrete runtime stack step. -/
noncomputable def sourcePaidAdaptiveStepClientProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation × Unit)
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (prodBitEncoding (Full P L fallback operation)
        unitBitEncoding)
      (Full P L fallback operation) :=
  (sourcePaidAdaptivePhysicalStepProgram P L fallback operation
    default capConstant capExponent).comp
      (projectFirst (Full P L fallback operation)
        unitBitEncoding)

/-- The step client ignores its marker and performs one source-paid adaptive physical step on the
    state. -/
@[simp] theorem sourcePaidAdaptiveStepClientProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (marker : Unit) :
    (sourcePaidAdaptiveStepClientProgram P L fallback operation
      default capConstant capExponent).run (state, marker) =
      (sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state := by
  rfl

/-- Fixed polynomial allowance for the whole physical successor
state, extracted once from the proved original-source size bound. -/
noncomputable def sourcePaidAdaptiveCapPolynomial
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) : Polynomial ℕ :=
  Classical.choose
    (sourcePaidAdaptivePhysicalOriginalSourceBudget_poly P L).exists_polynomial_majorant

/-- The original-source budget of the adaptive fold is bounded by the cap polynomial. -/
theorem sourcePaidAdaptiveOriginalBudget_le_capPolynomial
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) :
    sourcePaidAdaptivePhysicalOriginalSourceBudget P L sourceBits ≤
      (sourcePaidAdaptiveCapPolynomial P L).eval sourceBits := by
  exact (Classical.choose_spec
    (sourcePaidAdaptivePhysicalOriginalSourceBudget_poly P L).exists_polynomial_majorant)
      sourceBits

/-- Print the fixed state cap from the original checked CSP length.
The chosen polynomial is a compile-time constant determined by the
fixed presentation and language. -/
noncomputable def sourcePaidAdaptiveCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) :
    Program
      (BuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev)
      ℕ
      (builtSourcePaidSuccessorSourceEncoding P L hfinite
        fallback operation hmalTsev)
      unaryNatBitEncoding := by
  let Built := builtSourcePaidSuccessorSourceEncoding P L
    hfinite fallback operation hmalTsev
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let C := checkedRawCSPBitEncoding L
  let Base := prodBitEncoding C natBitEncoding
  let raw : Program _ (SourcePaidPacketStackSource P L fallback
      operation) Built Source :=
    Program.eraseSubtype Source
      (IsBuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev)
  let base : Program _ (CheckedRawCSP L × ℕ)
      Built Base :=
    (sourcePaidSuccessorBaseProgram P L fallback operation).comp
      raw
  let checked : Program _ (CheckedRawCSP L) Built C :=
    (projectFirst C natBitEncoding).comp base
  let sourceBits : Program _ ℕ Built unaryNatBitEncoding :=
    (physicalEncodingSizeUnary C).comp checked
  exact (fixedNaturalPolynomialEval
    (sourcePaidAdaptiveCapPolynomial P L)).comp sourceBits

/-- The adaptive cap program computes the cap. -/
@[simp] theorem sourcePaidAdaptiveCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev) :
    (sourcePaidAdaptiveCapProgram P L hfinite fallback
      operation hmalTsev).run source =
      (sourcePaidAdaptiveCapPolynomial P L).eval
        ((checkedRawCSPBitEncoding L).size
          source.val.val.1) := by
  rfl

/-- The fixed unary cap dominates any exact mutable adaptive state
attached to the actual lower frame printed by a source-built stack.
The registry and cache invariants are proof-side resources for the
capped-fold correctness theorem. -/
theorem sourcePaidAdaptiveBuiltState_size_le_capProgram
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
      fallback operation hmalTsev)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.val.1, source.val.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source.val source.property.2.2)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val) stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.val.1, source.val.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source.val source.property.2.2))
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
      fallback operation hmalTsev defaultRecord).run source
    (Full P L fallback operation).size
      (frame, (registry.rows.map List.ofFn,
        ((stack, cache), lastRow))) ≤
      (sourcePaidAdaptiveCapProgram P L hfinite fallback
        operation hmalTsev).run source := by
  have hbound :=
    sourcePaidBuiltLowerAdaptiveFullState_size_le_originalSourceBudget
      P L certificate hfinite fallback operation hmalTsev
      hcommon defaultRecord source.val source.property.1
      source.property.2.1 source.property.2.2
      registry stack hstack cache hcache lastRow hlast
  have hcap := sourcePaidAdaptiveOriginalBudget_le_capPolynomial
    P L ((checkedRawCSPBitEncoding L).size source.val.val.1)
  calc
    (Full P L fallback operation).size
      ((builtSourcePaidSuccessorFrameProgram P L hfinite
        fallback operation hmalTsev defaultRecord).run source,
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
          simpa only [builtSourcePaidSuccessorFrameProgram_run,
            sourcePaidBuiltLowerTypeSearchSourceProgram_run]
            using hbound
    _ ≤ (sourcePaidAdaptiveCapProgram P L hfinite fallback
        operation hmalTsev).run source := by
          rw [sourcePaidAdaptiveCapProgram_run]
          exact hcap

/-- The source-paid one-step client is iterated once per encoded
action marker under an explicit unary payload cap. -/
noncomputable def sourcePaidAdaptiveCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    Program
      ((ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
          operation) × List Unit)
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (inputEncoding
        (cappedThreadStateEncoding (Full P L fallback operation))
        unitBitEncoding)
      (cappedThreadStateEncoding (Full P L fallback operation)) :=
  cappedThreadFold (Full P L fallback operation)
    unitBitEncoding
    (sourcePaidAdaptiveStepClientProgram P L fallback operation
      default capConstant capExponent) reset

/-- The source frame prints its own physical root state and the
fixed-domain action markers. The cap is supplied as the first input
component at this intermediate interface. -/
noncomputable def sourcePaidAdaptivePreparedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    Program
      (ℕ × (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d))
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (prodBitEncoding unaryNatBitEncoding
        (Static P L fallback operation))
      (cappedThreadStateEncoding (Full P L fallback operation)) := by
  let St := Static P L fallback operation
  let In := prodBitEncoding unaryNatBitEncoding St
  let H := Full P L fallback operation
  let cap : Program _ ℕ In unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding St
  let source : Program _
      (SourcePaidPacketStackSource P L fallback operation ×
        SplitLocalClassState d)
      In St :=
    projectSecond unaryNatBitEncoding St
  let initial : Program _
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In H :=
    (sourcePaidAdaptiveInitialStateProgram P L fallback
      operation).comp source
  let markers : Program _ (List Unit) In
      (listBitEncoding unitBitEncoding) :=
    (adaptivePhysicalSearchMarkersProgram
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) d).comp source
  let prepared : Program _
      ((ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
          operation) × List Unit)
      In (inputEncoding
        (cappedThreadStateEncoding H) unitBitEncoding) :=
    (cap.fanout initial).fanout markers
  exact (sourcePaidAdaptiveCappedFoldProgram P L fallback
    operation default capConstant capExponent reset).comp
      prepared

/-- The prepared fold program iterates the adaptive step from the initial state. -/
@[simp] theorem sourcePaidAdaptivePreparedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (cap : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (frame : SplitLocalClassState d) :
    (sourcePaidAdaptivePreparedFoldProgram P L fallback
      operation default capConstant capExponent reset).run
        (cap, (source, frame)) =
      (sourcePaidAdaptiveCappedFoldProgram P L fallback operation
        default capConstant capExponent reset).run
          ((cap,
            (sourcePaidAdaptiveInitialStateProgram P L fallback
              operation).run (source, frame)),
            (adaptivePhysicalSearchMarkersProgram
              (sourcePaidPacketStackSourceEncoding P L fallback
                operation) d).run (source, frame)) := by
  rfl

/-- A fixed polynomial cap and the stored top packet produce the
complete costed physical search machine. Its input contains only
the checked CSP and its already built packet stack; the provenance
proof is erased. -/
noncomputable def sourcePaidAdaptiveSourceCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    Program
      (BuiltSourcePaidSuccessorSource P L hfinite fallback
        operation hmalTsev)
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (builtSourcePaidSuccessorSourceEncoding P L hfinite
        fallback operation hmalTsev)
      (cappedThreadStateEncoding (Full P L fallback operation)) :=
  (sourcePaidAdaptivePreparedFoldProgram P L fallback operation
    default capConstant capExponent reset).comp
      ((sourcePaidAdaptiveCapProgram P L hfinite fallback
        operation hmalTsev).fanout
        (builtSourcePaidSuccessorFrameProgram P L hfinite
          fallback operation hmalTsev defaultRecord))

/-- The source-capped adaptive fold program runs the prepared fold on the cap computed from the
    source and the built successor frame of the source. -/
@[simp] theorem sourcePaidAdaptiveSourceCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : BuiltSourcePaidSuccessorSource P L hfinite fallback
      operation hmalTsev) :
    (sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
      fallback operation hmalTsev defaultRecord default
      capConstant capExponent reset).run source =
    (sourcePaidAdaptivePreparedFoldProgram P L fallback
      operation default capConstant capExponent reset).run
      ((sourcePaidAdaptiveCapProgram P L hfinite fallback
        operation hmalTsev).run source,
        (builtSourcePaidSuccessorFrameProgram P L hfinite
          fallback operation hmalTsev defaultRecord).run
            source) := by
  rfl

end SymPlGH.Problem.CaiChen
