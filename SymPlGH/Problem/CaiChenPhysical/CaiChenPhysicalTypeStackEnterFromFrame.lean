module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalPinnedScanner
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRows

/-!
# Enter a physical type-search frame from the supplied Mal'tsev frame

The controller reads the top physical prefix, computes its next
values with the source-paid prefix-extension and pinned-frame
scanner, and stores the resulting row in the top stack frame.
The exact stack and semantic-invariant theorems are separate from
the scanner's frame-resource theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackEnterFromFrame (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeStackEnterFromFrame (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeStackEnterFromFrame d)
abbrev Rows_caiChenPhysicalTypeStackEnterFromFrame (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d)
abbrev Markers_caiChenPhysicalTypeStackEnterFromFrame := listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTypeStackEnterFromFrame (d : ℕ) := prodBitEncoding Markers_caiChenPhysicalTypeStackEnterFromFrame (Rows_caiChenPhysicalTypeStackEnterFromFrame d)
abbrev CaiChenPhysicalTypeStackEnterFromFrame.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackEnterFromFrame
abbrev CaiChenPhysicalTypeStackEnterFromFrame.Frame (d : ℕ) := physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackEnterFromFrame (d : ℕ) := prodBitEncoding (State_caiChenPhysicalTypeStackEnterFromFrame d) (Stack d)

/-- Source-paid entry action. An empty input stack stays empty. -/
noncomputable def physicalTypeStackEnterFromFrameProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (PhysicalTypeStackFrame d))
      (List (PhysicalTypeStackFrame d))
      (Input_caiChenPhysicalTypeStackEnterFromFrame d) (Stack d) := by
  let In := Input_caiChenPhysicalTypeStackEnterFromFrame d
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenPhysicalTypeStackEnterFromFrame d) :=
    projectFirst (State_caiChenPhysicalTypeStackEnterFromFrame d) (Stack d)
  let stack : Program _
      (List (PhysicalTypeStackFrame d))
      In (Stack d) :=
    projectSecond (State_caiChenPhysicalTypeStackEnterFromFrame d) (Stack d)
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let topOption : Program _
      (Option (PhysicalTypeStackFrame d))
      In (optionBitEncoding (Frame d)) :=
    (selectOptionalFramedList (Frame d)).comp
      (zero.fanout stack)
  let top : Program _
      (PhysicalTypeStackFrame d)
      In (Frame d) :=
    (optionGetD (Frame d)
      (false, ([], ([], [])))).comp
        topOption
  let fields : Program _
      (List (Fin d) ×
        (List (Fin d) × List (List (Fin d))))
      In (prodBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d)
        (prodBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d) (Rows_caiChenPhysicalTypeStackEnterFromFrame d))) :=
    (projectSecond boolBitEncoding
      (prodBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d)
        (prodBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d)
          (Rows_caiChenPhysicalTypeStackEnterFromFrame d)))).comp top
  let pre : Program _ (List (Fin d))
      In (Row_caiChenPhysicalTypeStackEnterFromFrame d) :=
    (projectFirst (Row_caiChenPhysicalTypeStackEnterFromFrame d)
      (prodBitEncoding (Row_caiChenPhysicalTypeStackEnterFromFrame d)
        (Rows_caiChenPhysicalTypeStackEnterFromFrame d))).comp fields
  let nextValues : Program _
      (List (Fin d)) In (Row_caiChenPhysicalTypeStackEnterFromFrame d) :=
    (physicalPinnedNextValuesProgram
      d default operation).comp
        (state.fanout pre)
  exact (physicalTypeStackEnterProgram d).comp
    (stack.fanout nextValues)

/-- The enter-from-frame program enters the top frame with the next values read from the Mal'tsev
    frame. -/
@[simp] theorem physicalTypeStackEnterFromFrameProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d)) :
    (physicalTypeStackEnterFromFrameProgram
      d default operation).run
        ((markers, rows), stack) =
      match stack with
      | [] => []
      | frame :: rest =>
          physicalTypeStackEnteredFrame frame
            ((physicalPinnedNextValuesProgram
              d default operation).run
                ((markers, rows),
                  frame.2.1)) :: rest := by
  cases stack with
  | nil =>
      simp [physicalTypeStackEnterFromFrameProgram]
  | cons frame rest =>
      simp [physicalTypeStackEnterFromFrameProgram]

/-- Entering the top frame preserves value-to-row
alignment when the stored next-value row is the scanner row.
The scanner function may be any function with that same result. -/
theorem physicalTypeStackEnterProgram_preserves_alignment
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label nextValues
        (frame :: rest))
    (scanned : List (Fin d))
    (hscanned : scanned = nextValues frame.2.1) :
    IsAlignedPhysicalTypeStack
      support label nextValues
        ((physicalTypeStackEnterProgram d).run
          (frame :: rest, scanned)) := by
  have hrest : IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some frame.2.1) rest :=
    haligned.2
  rw [physicalTypeStackEnterProgram_run]
  change IsAlignedPhysicalTypeFrame
      support label nextValues none
        (physicalTypeStackEnteredFrame
          frame scanned) ∧
    IsAlignedPhysicalTypeStackFrom
      support label nextValues
        (some frame.2.1) rest
  refine ⟨?_, hrest⟩
  simp [IsAlignedPhysicalTypeFrame,
    physicalTypeStackEnteredFrame,
    hscanned, PhysicalChildRowsAligned,
    IsActivePhysicalChild]

/-- Entering a fresh nonterminal frame preserves all cached child
rows: the new top has none, and the lower frames are unchanged. -/
theorem physicalTypeStackEnterProgram_preserves_cachedRows
    {d n : ℕ}
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hlen : frame.2.1.length < n)
    (scanned : List (Fin d)) :
    ArePhysicalReturnedRowsCached (n := n)
      cache
        ((physicalTypeStackEnterProgram d).run
          (frame :: rest, scanned)) := by
  rw [physicalTypeStackEnterProgram_run]
  intro current hcurrent hentered
  rcases List.mem_cons.mp hcurrent with
    htop | hlower
  · subst current
    refine ⟨by simpa
      [physicalTypeStackEnteredFrame]
      using hlen, ?_⟩
    simp [physicalTypeStackEnteredFrame]
  · exact hcached current
      (by simp [hlower]) hentered

/-- Source-paid frame entry preserves alignment for the scanner
function obtained from the same physical source frame. -/
theorem physicalTypeStackEnterFromFrameProgram_preserves_alignment
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest)) :
    IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        ((physicalTypeStackEnterFromFrameProgram
          d default operation).run
            ((markers, rows),
              frame :: rest)) := by
  simpa only
    [physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
    using
      physicalTypeStackEnterProgram_preserves_alignment
        support label _ frame rest haligned
          _ rfl

/-- Source-paid entry preserves the bounded physical stack on a
nonempty stack; scanner deduplication is unconditional. -/
theorem physicalTypeStackEnterFromFrameProgram_preserves_bounded
    (d n : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackEnterFromFrameProgram
        d default operation).run
          ((markers, rows), stack)) := by
  cases stack with
  | nil =>
      simpa only
        [physicalTypeStackEnterFromFrameProgram_run]
          using hstack
  | cons frame rest =>
      simpa only
        [physicalTypeStackEnterFromFrameProgram_run,
          physicalTypeStackEnterProgram_run]
        using
          physicalTypeStackEnterProgram_preserves_bounded
            d n (frame :: rest) _ hstack
              (physicalPinnedNextValuesProgram_nodup
                d default operation markers rows
                  frame.2.1)

/-- Source-paid entry preserves the cached-row invariant when the
current prefix is nonterminal. -/
theorem physicalTypeStackEnterFromFrameProgram_preserves_cachedRows
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hlen : frame.2.1.length < n) :
    ArePhysicalReturnedRowsCached (n := n)
      cache
        ((physicalTypeStackEnterFromFrameProgram
          d default operation).run
            ((markers, rows),
              frame :: rest)) := by
  simpa only
    [physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
    using
      physicalTypeStackEnterProgram_preserves_cachedRows
        cache frame rest hcached hlen _

end SymPlGH.Problem.CaiChen
