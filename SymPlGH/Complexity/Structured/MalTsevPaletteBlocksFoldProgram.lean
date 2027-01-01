module

public import SymPlGH.Complexity.Structured.MalTsevCSPFrameProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# A fixed finite palette of constraint arities

The compile-time arity list determines a finite sequence of
homogeneous constraint folds. The public input carries one physical
framed block per palette position. Selection and suffix extraction
scan those frames; the code is total on short or extra block lists.
This avoids an input-dependent projected-closure exponent.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevPaletteBlocksFoldProgram.F (d : ℕ) := finBitEncoding d
open MalTsevPaletteBlocksFoldProgram
abbrev MalTsevPaletteBlocksFoldProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevPaletteBlocksFoldProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevPaletteBlocksFoldProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevPaletteBlocksFoldProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevPaletteBlocksFoldProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevPaletteBlocksFoldProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevPaletteBlocksFoldProgram.Block (d : ℕ) :=
  listBitEncoding (Constraint d)
abbrev MalTsevPaletteBlocksFoldProgram.Blocks (d : ℕ) :=
  listBitEncoding (Block d)
abbrev MalTsevPaletteBlocksFoldProgram.Input (d : ℕ) :=
  prodBitEncoding (State d) (Blocks d)

/-- Exact semantic recursion over the fixed arity list. Missing
blocks are interpreted as empty; extra blocks are ignored. -/
noncomputable def malTsevPaletteBlocksFold
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    List ℕ →
    (List Unit × List (List (Fin d))) →
    List (List (List ℕ × List (List (Fin d)))) →
    List Unit × List (List (Fin d))
  | [], state, _ => state
  | arity :: rest, state, blocks =>
      let first := blocks[0]?.getD []
      let next :=
        (malTsevConstraintFoldProgram d arity
          default operation).run (state, first)
      malTsevPaletteBlocksFold default operation
        rest next (blocks.drop 1)

/-- Composition over a compile-time finite list of arities. -/
noncomputable def malTsevPaletteBlocksFoldProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    (arities : List ℕ) →
    Program
      ((List Unit × List (List (Fin d))) ×
        List (List (List ℕ × List (List (Fin d)))))
      (List Unit × List (List (Fin d)))
      (Input d) (State d)
  | [] => projectFirst (State d) (Blocks d)
  | arity :: rest => by
      let S := State d
      let B := Block d
      let Bs := Blocks d
      let In := Input d
      let state : Program _
          (List Unit × List (List (Fin d))) In S :=
        projectFirst S Bs
      let blocks : Program _
          (List (List (List ℕ × List (List (Fin d)))))
          In Bs :=
        projectSecond S Bs
      let zero : Program _ ℕ In natBitEncoding :=
        constant In natBitEncoding 0
      let one : Program _ ℕ In natBitEncoding :=
        constant In natBitEncoding 1
      let first : Program _
          (List (List ℕ × List (List (Fin d))))
          In B :=
        (selectFramedListGetD B []).comp
          (zero.fanout blocks)
      let tail : Program _
          (List (List (List ℕ × List (List (Fin d)))))
          In Bs :=
        (dropVariableFramedList B).comp
          (one.fanout blocks)
      let next : Program _
          (List Unit × List (List (Fin d)))
          In S :=
        (malTsevConstraintFoldProgram d arity
          default operation).comp
            (state.fanout first)
      exact
        (malTsevPaletteBlocksFoldProgram d
          default operation rest).comp
            (next.fanout tail)

/-- The program computes the fold of all palette constraint blocks into the state. -/
@[simp] theorem malTsevPaletteBlocksFoldProgram_run
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arities : List ℕ)
    (state : List Unit × List (List (Fin d)))
    (blocks : List (List (List ℕ × List (List (Fin d))))) :
    (malTsevPaletteBlocksFoldProgram d default
      operation arities).run (state, blocks) =
      malTsevPaletteBlocksFold default operation
        arities state blocks := by
  induction arities generalizing state blocks with
  | nil => rfl
  | cons arity rest ih =>
      simp [malTsevPaletteBlocksFoldProgram,
        malTsevPaletteBlocksFold, ih]

end SymPlGH.Complexity.Structured
