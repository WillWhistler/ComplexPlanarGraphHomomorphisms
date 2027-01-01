module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitPhysicalRayTableSource
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalSupportFrameProjection

/-!
# Higher ray table from constituent class states

The previous level supplies physical constituent class frames. A
costed union expansion prints the current original-marginal support
frame, and the adaptive controller prints its complete physical ray
table. The class-state cover, preservation, exact scalar, and
finite-type resources are stated separately.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenHigherClassStatesRayTableSource.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenHigherClassStatesRayTableSource
abbrev ClassStates (d : ℕ) :=
  List (ClassState d)
abbrev CaiChenHigherClassStatesRayTableSource.MarkersEncoding :=
  listBitEncoding unitBitEncoding
abbrev CaiChenHigherClassStatesRayTableSource.RowsEncoding (d : ℕ) :=
  listBitEncoding (listBitEncoding (finBitEncoding d))
abbrev CaiChenHigherClassStatesRayTableSource.StateEncoding (d : ℕ) :=
  prodBitEncoding MarkersEncoding (RowsEncoding d)
abbrev StatesEncoding (d : ℕ) :=
  listBitEncoding (StateEncoding d)
noncomputable abbrev HigherSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding
      (checkedRawCSPBitEncoding L) natBitEncoding)
    (prodBitEncoding MarkersEncoding
      (StatesEncoding d))

/-- Physical constituent frames cover the current original-marginal
support; the cover label need not be encoded. The exact scalar is
required only at this split. -/
def IsValidHigherClassStatesRaySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × ClassStates d)) : Prop :=
  let base := source.1
  let markers := source.2.1
  let states := source.2.2
  ((originalMarginalPrefixArity P L base + 1) +
      base.2 = base.1.val.variableCount) ∧
    IsExactOriginalMarginalScalarAt P L scalar base ∧
    PreservesRelation operation
      (OriginalMarginalRowSupported P L base) ∧
    markers.length = originalMarginalPrefixArity P L base ∧
    ∃ (label : (Fin
        (originalMarginalPrefixArity P L base) → Fin d) →
          Fin d)
      (classOf : ClassState d → Fin d),
      OriginalMarginalClassStateCover P L base
        label states classOf ∧
      (∀ state ∈ states,
        state.1.length =
          originalMarginalPrefixArity P L base ∧
        (∀ row ∈ state.2,
          row.length =
            originalMarginalPrefixArity P L base) ∧
        PreservesRelation operation
          (LabelledClassFiber
            (OriginalMarginalRowSupported P L base)
            label (classOf state)) ∧
        MalTsevFrame
          (LabelledClassFiber
            (OriginalMarginalRowSupported P L base)
            label (classOf state))
          (fun tuple => List.ofFn tuple ∈ state.2))

/-- Expanding the supplied constituent frames gives a valid
physical input for the certified adaptive ray-table program. -/
theorem higherClassStates_expandedFrame_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × ClassStates d))
    (hsource : IsValidHigherClassStatesRaySource P L
      operation scalar source) :
    let rows := (unionExpandedFrameProgram d default
      operation).run source.2
    IsValidPhysicalRayTableSource P L operation scalar
      (source.1, (source.2.1, rows)) := by
  obtain ⟨hcount, hscalar, hpreserves, hmarkers,
    label, classOf, hcover, hstates⟩ := hsource
  let rows := (unionExpandedFrameProgram d default
    operation).run source.2
  have hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L
        source.1 := by
    intro row hrow
    change row ∈ (unionExpandedFrameProgram d default
      operation).run (source.2.1, source.2.2) at hrow
    rw [unionExpandedFrameProgram_run] at hrow
    exact unionExpandedFrameRows_length default
      operation hmalTsev
      (fun state => LabelledClassFiber
        (OriginalMarginalRowSupported P L source.1)
        label (classOf state)) source.2.2 hstates
      source.2.1 hmarkers row hrow
  have hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L source.1)
      (fun tuple => List.ofFn tuple ∈ rows) :=
    originalMarginal_supportFrame_from_classStates
      P L source.1 default operation hmalTsev
      hpreserves label source.2.2 classOf hcover
      hstates source.2.1 hmarkers
  exact ⟨hcount, hscalar, hpreserves,
    hmarkers, hrows, hframe⟩

/-- The printed union frame is a polynomial-time preprocessing
step on the encoded constituent class states. -/
noncomputable def higherClassStatesFrameSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × ClassStates d))
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      (HigherSourceEncoding P L)
      (prodBitEncoding
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (physicalTypeSearchSourceEncoding d)) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Markers := MarkersEncoding
  let States := StatesEncoding d
  let Context := prodBitEncoding Markers States
  let In := HigherSourceEncoding P L
  let base : Program _ _ In Base :=
    projectFirst Base Context
  let context : Program _ _ In Context :=
    projectSecond Base Context
  let markers : Program _ _ In Markers :=
    (projectFirst Markers States).comp context
  let rows : Program _ _ In (RowsEncoding d) :=
    (unionExpandedFrameProgram d default operation).comp
      context
  exact base.fanout (markers.fanout rows)

/-- The frame source program builds the higher class frame source. -/
@[simp] theorem higherClassStatesFrameSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × ClassStates d)) :
    (higherClassStatesFrameSourceProgram P L default
      operation).run source =
      (source.1, (source.2.1,
        (unionExpandedFrameProgram d default
          operation).run source.2)) := by
  simp [higherClassStatesFrameSourceProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run]

/-- A checked standard-TM2 program prints the current support-frame
source from physical constituent class states. The proof of class
coverage is erased from its input encoding. -/
noncomputable def higherClassStatesPhysicalSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      {source : (CheckedRawCSP L × ℕ) ×
          (List Unit × ClassStates d) //
        IsValidHigherClassStatesRaySource P L
          operation scalar source}
      {source : (CheckedRawCSP L × ℕ) ×
          (List Unit × List (List (Fin d))) //
        IsValidPhysicalRayTableSource P L
          operation scalar source}
      (BitEncoding.restrict
        (HigherSourceEncoding P L)
        (IsValidHigherClassStatesRaySource P L
          operation scalar))
      (BitEncoding.restrict
        (prodBitEncoding
          (prodBitEncoding
            (checkedRawCSPBitEncoding L) natBitEncoding)
          (physicalTypeSearchSourceEncoding d))
        (IsValidPhysicalRayTableSource P L
          operation scalar)) := by
  let raw := higherClassStatesFrameSourceProgram
    P L default operation
  let restricted := raw.restrictInput
    (predicate := IsValidHigherClassStatesRaySource
      P L operation scalar)
  apply restricted.certifyOutput
  intro source
  change IsValidPhysicalRayTableSource P L
    operation scalar
      ((higherClassStatesFrameSourceProgram P L default
        operation).run source.val)
  rw [higherClassStatesFrameSourceProgram_run]
  exact higherClassStates_expandedFrame_valid
    P L default operation hmalTsev scalar
      source.val source.property

/-- The higher class states source program keeps the base and markers of the source and replaces
    its class states by their union-expanded frame. -/
@[simp] theorem higherClassStatesPhysicalSourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : {source : (CheckedRawCSP L × ℕ) ×
        (List Unit × ClassStates d) //
      IsValidHigherClassStatesRaySource P L
        operation scalar source}) :
    ((higherClassStatesPhysicalSourceProgram P L
      default operation hmalTsev scalar).run
        source).val =
      (source.val.1, (source.val.2.1,
        (unionExpandedFrameProgram d default
          operation).run source.val.2)) := by
  change (higherClassStatesFrameSourceProgram P L
    default operation).run source.val = _
  exact higherClassStatesFrameSourceProgram_run
    P L default operation source.val

end SymPlGH.Problem.CaiChen
