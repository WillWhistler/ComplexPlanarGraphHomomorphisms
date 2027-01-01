module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPowerParallelEdge
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed parallel-edge writer for checked pinned graphs

The physical graph field is passed to the established parallel-edge
writer. The ordered numeric pin row is copied without modification.
The edge copy count is a unary input field.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPinnedParallelEdgeProgram.U := unaryNatBitEncoding
open GraphMatrixPinnedParallelEdgeProgram
abbrev GraphMatrixPinnedParallelEdgeProgram.PinList := listBitEncoding rawGraphPinBitEncoding
noncomputable abbrev GraphMatrixPinnedParallelEdgeProgram.Raw := rawPinnedGraphCodeBitEncoding
noncomputable abbrev GraphMatrixPinnedParallelEdgeProgram.RawInput := prodBitEncoding Raw U

/-- Physical writer for the graph field with the same pin row. -/
noncomputable def rawPinnedParallelEdgeProgram :
    Program (RawPinnedGraphCode × ℕ) RawPinnedGraphCode
      RawInput Raw := by
  let source := projectFirst Raw U
  let copies := projectSecond Raw U
  let graph := (projectFirst bitEncoding PinList).comp source
  let pins := (projectSecond bitEncoding PinList).comp source
  let repeated := parallelEdgeQueryProgram.comp
    (graph.fanout copies)
  exact repeated.fanout pins

/-- The raw program replaces the graph with its parallel edge code and keeps the pins. -/
@[simp] theorem rawPinnedParallelEdgeProgram_run
    (source : RawPinnedGraphCode) (copies : ℕ) :
    rawPinnedParallelEdgeProgram.run (source, copies) =
      (fullSupportParallelEdgeCode source.1 copies, source.2) := by
  change (parallelEdgeQueryProgram.run (source.1, copies),
    source.2) = _
  rw [parallelEdgeQueryProgram_run]

/-- The pinned parallel edge code consists of the parallel edge code of the graph and the original
    pins. -/
theorem pinnedParallelEdgeCode_raw
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (pinnedParallelEdgeCode source copies).val =
      (fullSupportParallelEdgeCode source.val.1 copies,
        source.val.2) := by
  change
    (fullSupportParallelEdgeCode source.val.1 copies,
      source.pins.map (fun pin =>
        (pin.1.val, pin.2.val))) = _
  rw [pinnedGraphCode_pins_raw]

/-- Standard-TM2 pinned parallel-edge writer with unary copy count. -/
noncomputable def pinnedParallelEdgeProgram
    (d : ℕ) :
    Program (PinnedGraphCode d × ℕ) (PinnedGraphCode d)
      (prodBitEncoding (pinnedGraphCodeBitEncoding d) U)
      (pinnedGraphCodeBitEncoding d) := by
  have hpoly : PolytimeComputable
      (prodBitEncoding (pinnedGraphCodeBitEncoding d) U)
      (pinnedGraphCodeBitEncoding d)
      (fun input : PinnedGraphCode d × ℕ =>
        pinnedParallelEdgeCode input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : PinnedGraphCode d × ℕ =>
        (input.1.val, input.2))
      (function := fun input : PinnedGraphCode d × ℕ =>
        pinnedParallelEdgeCode input.1 input.2)
      (raw := rawPinnedParallelEdgeProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, copies⟩
      change Raw.encode (rawPinnedParallelEdgeProgram.run
        (source.val, copies)) =
          Raw.encode (pinnedParallelEdgeCode source copies).val
      rw [rawPinnedParallelEdgeProgram_run,
        pinnedParallelEdgeCode_raw]
  exact Program.ofPolytime _ _ _ hpoly

/-- The parallel edge program copies each edge of a pinned graph. -/
@[simp] theorem pinnedParallelEdgeProgram_run
    {d : ℕ} (source : PinnedGraphCode d) (copies : ℕ) :
    (pinnedParallelEdgeProgram d).run (source, copies) =
      pinnedParallelEdgeCode source copies := rfl

end SymPlGH.Problem.GraphMatrix
