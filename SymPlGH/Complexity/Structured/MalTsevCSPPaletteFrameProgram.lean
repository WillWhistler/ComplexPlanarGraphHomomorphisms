module

public import SymPlGH.Complexity.Structured.MalTsevPaletteBlocksFoldCorrect
public import SymPlGH.Complexity.Structured.MalTsevFullFrameSemantic

/-!
# Fixed finite palette CSP frame constructor

The arity list is part of the fixed program, not an input. The input
contains variable markers and one physically framed constraint block
per palette position. The source-paid full-relation frame is printed
first, then each homogeneous block is processed by its fixed-arity
polynomial fold. This is a palette-level frame construction from a
supplied Mal'tsev operation and preserved support tables.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevCSPPaletteFrameProgram.F (d : ℕ) := finBitEncoding d
open MalTsevCSPPaletteFrameProgram
abbrev MalTsevCSPPaletteFrameProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevCSPPaletteFrameProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevCSPPaletteFrameProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevCSPPaletteFrameProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevCSPPaletteFrameProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevCSPPaletteFrameProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevCSPPaletteFrameProgram.Block (d : ℕ) :=
  listBitEncoding (Constraint d)
abbrev MalTsevCSPPaletteFrameProgram.Blocks (d : ℕ) :=
  listBitEncoding (Block d)
abbrev MalTsevCSPPaletteFrameProgram.Input (d : ℕ) :=
  prodBitEncoding Markers (Blocks d)

/-- The program constructing the frame of a CSP instance over a fixed finite palette. -/
noncomputable def malTsevCSPPaletteFrameProgram
    (d : ℕ) (arities : List ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit ×
        List (List (List ℕ × List (List (Fin d)))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let Bs := Blocks d
  let In := Input d
  let markers : Program _ (List Unit) In M :=
    projectFirst M Bs
  let blocks : Program _
      (List (List (List ℕ × List (List (Fin d)))))
      In Bs :=
    projectSecond M Bs
  let frame : Program _
      (List (List (Fin d))) In Rs :=
    (malTsevFullFrameProgram d default).comp markers
  let initial : Program _
      (List Unit × List (List (Fin d))) In
      (State d) :=
    markers.fanout frame
  let folded : Program _
      (List Unit × List (List (Fin d))) In
      (State d) :=
    (malTsevPaletteBlocksFoldProgram d default
      operation arities).comp
        (initial.fanout blocks)
  exact (projectSecond M Rs).comp folded

/-- The palette frame program folds the constraint blocks into the full frame on the given markers. -/
@[simp] theorem malTsevCSPPaletteFrameProgram_run
    (d : ℕ) (arities : List ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (blocks : List
      (List (List ℕ × List (List (Fin d))))) :
    (malTsevCSPPaletteFrameProgram d arities
      default operation).run (markers, blocks) =
      ((malTsevPaletteBlocksFoldProgram d default
        operation arities).run
          ((markers,
            (malTsevFullFrameProgram d default).run
              markers), blocks)).2 := by
  simp [malTsevCSPPaletteFrameProgram]

/-- The fixed-palette constructor prints a common-prefix frame for
the exact conjunction of all grouped support constraints. -/
theorem malTsevCSPPaletteFrameProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (hspec : MalTsevPaletteBlocksSpec n default
      operation arities blocks) :
    MalTsevFrame
      (MalTsevPaletteConjunction default
        (fun _ : Fin n → Fin d => True) blocks)
      (fun tuple => List.ofFn tuple ∈
        (malTsevCSPPaletteFrameProgram d arities
          default operation).run
            (markers, blocks)) := by
  rw [malTsevCSPPaletteFrameProgram_run]
  apply malTsevPaletteBlocksFoldProgram_isFrame
    default operation hmalTsev
    (fun _ : Fin n → Fin d => True)
    (by intro _ _ _ _ _ _; trivial)
    markers hlen hn
    ((malTsevFullFrameProgram d default).run
      markers)
    (by
      intro row hrow
      rw [malTsevFullFrameProgram_run] at hrow
      exact (malTsevFullFrameRows_row_length
        default markers row hrow).trans hlen)
    (malTsevFullFrameProgram_isFrame_on_markers
      default markers hlen)
    arities blocks hspec

/-- Every row printed by the palette frame program on `n` markers has length `n`. -/
theorem malTsevCSPPaletteFrameProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (arities : List ℕ)
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevCSPPaletteFrameProgram d arities
        default operation).run
          (markers, blocks)) :
    row.length = n := by
  rw [malTsevCSPPaletteFrameProgram_run]
    at hrow
  apply malTsevPaletteBlocksFoldProgram_row_length
    default operation markers hlen
    ((malTsevFullFrameProgram d default).run
      markers)
  · intro source hsource
    rw [malTsevFullFrameProgram_run] at hsource
    exact (malTsevFullFrameRows_row_length
      default markers source hsource).trans hlen
  · exact hrow

end SymPlGH.Complexity.Structured
