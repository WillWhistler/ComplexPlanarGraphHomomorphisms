module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapPairProgram
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapFrameProgram
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceFreshCacheProgram
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOriginalRows

/-!
# Physical source assembly for selected-coordinate class rows

The complete source encodes the original context, initial full frame,
arity markers, selected binary coordinate and class identifier. The
programs below print the adjacent word and numeric pair context,
construct the moved frame, compute a fresh type cache, and print
original-order class rows. Each part is a standard-TM2 program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenSelectedSwapSourceProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenSelectedSwapSourceProgram (d : ℕ) := listBitEncoding (F_caiChenSelectedSwapSourceProgram d)
abbrev Rows_caiChenSelectedSwapSourceProgram (d : ℕ) := listBitEncoding (Row_caiChenSelectedSwapSourceProgram d)
abbrev CaiChenSelectedSwapSourceProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenSelectedSwapSourceProgram d)
open CaiChenSelectedSwapSourceProgram
abbrev Markers_caiChenSelectedSwapSourceProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenSelectedSwapSourceProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenSelectedSwapSourceProgram (Rows_caiChenSelectedSwapSourceProgram d)

/-- The source of selected-coordinate class rows. -/
abbrev SelectedSwapSource
    (Context : Type) (d : ℕ) :=
  Context × ((List Unit × List (List (Fin d))) × ℕ)

/-- The bit encoding of `SelectedSwapSource Context d`. -/
abbrev selectedSwapSourceEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) (d : ℕ) :
    BitEncoding (SelectedSwapSource Context d) :=
  prodBitEncoding contextEncoding
    (prodBitEncoding (State_caiChenSelectedSwapSourceProgram d) natBitEncoding)

/-- The frame cache of a swap-sequence context. -/
abbrev SelectedSwapFrameCache
    (Context : Type) (d : ℕ) :=
  NumericSwapSequenceContext Context ×
    ((List Unit × List (List (Fin d))) ×
      List (List (List (Fin d))))

/-- The bit encoding of `SelectedSwapFrameCache Context d`. -/
abbrev selectedSwapFrameCacheEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) (d : ℕ) :
    BitEncoding (SelectedSwapFrameCache Context d) :=
  prodBitEncoding
    (numericSwapSequenceContextEncoding contextEncoding)
    (prodBitEncoding (State_caiChenSelectedSwapSourceProgram d) (Cache d))

/-- Build the moved context, capped frame and fresh physical cache
from one fully encoded source. -/
noncomputable def selectedSwapFrameCacheProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d) :
    Program
      (SelectedSwapSource Context d)
      (SelectedSwapFrameCache Context d)
      (selectedSwapSourceEncoding contextEncoding d)
      (selectedSwapFrameCacheEncoding contextEncoding d) := by
  let Rest := prodBitEncoding (State_caiChenSelectedSwapSourceProgram d) natBitEncoding
  let Input := selectedSwapSourceEncoding contextEncoding d
  let C := numericSwapSequenceContextEncoding contextEncoding
  let original : Program _ _ Input contextEncoding :=
    projectFirst contextEncoding Rest
  let rest : Program _ _ Input Rest :=
    projectSecond contextEncoding Rest
  let state : Program _ _ Input (State_caiChenSelectedSwapSourceProgram d) :=
    (projectFirst (State_caiChenSelectedSwapSourceProgram d) natBitEncoding).comp rest
  let chosen : Program _ _ Input natBitEncoding :=
    (projectSecond (State_caiChenSelectedSwapSourceProgram d) natBitEncoding).comp rest
  let markers : Program _ _ Input Markers_caiChenSelectedSwapSourceProgram :=
    (projectFirst Markers_caiChenSelectedSwapSourceProgram (Rows_caiChenSelectedSwapSourceProgram d)).comp state
  let pairs : Program _ _ Input
      (listBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)) :=
    selectedSwapNumericPairsProgram.comp
      (markers.fanout chosen)
  let movedContext : Program _ _ Input C :=
    original.fanout pairs
  let movedFrame : Program _ _ Input (State_caiChenSelectedSwapSourceProgram d) :=
    (selectedSwapCappedFrameProgram
      d default operation).comp (state.fanout chosen)
  let cacheSource : Program _ _ Input
      (numericSwapSequenceTypeSearchSourceEncoding
        contextEncoding d) :=
    movedContext.fanout movedFrame
  let cache : Program _ _ Input (Cache d) :=
    (numericSwapSequenceFreshCacheProgram
      contextEncoding d default operation arity support
      label oracle reset).comp cacheSource
  exact movedContext.fanout (movedFrame.fanout cache)

/-- The selected swap frame cache program returns the context moved by the selected swap pairs, the
    capped moved frame, and the fresh type cache of the moved context and frame. -/
@[simp] theorem selectedSwapFrameCacheProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d))) (chosen : ℕ) :
    let movedContext : NumericSwapSequenceContext Context :=
      (context,
        selectedSwapNumericPairsProgram.run (markers, chosen))
    let movedFrame :=
      (selectedSwapCappedFrameProgram d default operation).run
        ((markers, rows), chosen)
    (selectedSwapFrameCacheProgram contextEncoding d default
      operation arity support label oracle reset).run
        (context, ((markers, rows), chosen)) =
      (movedContext,
        (movedFrame,
          (numericSwapSequenceFreshCacheProgram
            contextEncoding d default operation arity support
            label oracle reset).run
              (movedContext, movedFrame))) := by
  rfl

/-- On a typed selected coordinate, every physical subprogram carries
the same adjacent word into the moved frame, numeric oracle context,
and fresh type cache. -/
theorem selectedSwapFrameCacheProgram_run_valid
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context)
    (markers : List Unit) (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hpositive : 0 < arity context)
    (chosen : Fin (arity context)) :
    let positions :=
      selectedSwapWordPositionsPositive hpositive chosen
    let movedContext : NumericSwapSequenceContext Context :=
      (context, positions.map fun pair =>
        (pair.1.val, pair.2.val))
    let movedFrame :=
      (adjacentCompressedCappedSequenceProgram
        d default operation).run
          ((markers, rows), positions.map fun pair => pair.1.val)
    (selectedSwapFrameCacheProgram contextEncoding d default
      operation arity support label oracle reset).run
        (context, ((markers, rows), chosen.val)) =
      (movedContext,
        (movedFrame,
          (numericSwapSequenceFreshCacheProgram
            contextEncoding d default operation arity support
            label oracle reset).run
              (movedContext, movedFrame))) := by
  rw [selectedSwapFrameCacheProgram_run]
  rw [selectedSwapNumericPairsProgram_run_valid
    hpositive markers hlen chosen]
  rw [selectedSwapCappedFrameProgram_run]
  rw [selectedSwapWordProgram_run_positive
    hpositive markers hlen chosen]

/-- Append the class identifier to the same full source. -/
abbrev SelectedSwapClassSource
    (Context : Type) (d : ℕ) :=
  SelectedSwapSource Context d × Fin d

/-- The bit encoding of `SelectedSwapClassSource Context d`. -/
abbrev selectedSwapClassSourceEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) (d : ℕ) :
    BitEncoding (SelectedSwapClassSource Context d) :=
  prodBitEncoding
    (selectedSwapSourceEncoding contextEncoding d) (F_caiChenSelectedSwapSourceProgram d)

/-- Standard-TM2 original-order class-row printer from the complete
physical selected-coordinate source. -/
noncomputable def selectedSwapSourceClassRowsProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d) :
    Program
      (SelectedSwapClassSource Context d)
      (List (List (Fin d)))
      (selectedSwapClassSourceEncoding contextEncoding d)
      (Rows_caiChenSelectedSwapSourceProgram d) := by
  let S := selectedSwapSourceEncoding contextEncoding d
  let Input := selectedSwapClassSourceEncoding contextEncoding d
  let source : Program _ _ Input S :=
    projectFirst S (F_caiChenSelectedSwapSourceProgram d)
  let classId : Program _ _ Input (F_caiChenSelectedSwapSourceProgram d) :=
    projectSecond S (F_caiChenSelectedSwapSourceProgram d)
  let prepared : Program _ _ Input
      (selectedSwapFrameCacheEncoding contextEncoding d) :=
    (selectedSwapFrameCacheProgram
      contextEncoding d default operation arity support
      label oracle reset).comp source
  exact (numericSwapSequenceOriginalClassRowsProgram
    contextEncoding d default operation arity support label
    oracle).comp (prepared.fanout classId)

/-- The selected swap source program assembles the class rows for a selected coordinate. -/
@[simp] theorem selectedSwapSourceClassRowsProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (source : SelectedSwapSource Context d)
    (classId : Fin d) :
    (selectedSwapSourceClassRowsProgram
      contextEncoding d default operation arity support label
      oracle reset).run (source, classId) =
      (numericSwapSequenceOriginalClassRowsProgram
        contextEncoding d default operation arity support label
        oracle).run
          ((selectedSwapFrameCacheProgram
            contextEncoding d default operation arity support
            label oracle reset).run source, classId) := by
  simp only [selectedSwapSourceClassRowsProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

end SymPlGH.Problem.CaiChen
