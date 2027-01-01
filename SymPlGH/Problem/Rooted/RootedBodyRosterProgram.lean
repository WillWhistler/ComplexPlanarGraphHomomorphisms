module

public import SymPlGH.Problem.GeneratedBodyRoster
public import SymPlGH.Problem.Numbered.NumberedBodyRootRead
public import PlanarHom.ColoringEmitterCodecs

/-!
# Initialise the measured body writer from the original root row

The rotation table supplies the root word. The root number and its
first retained port specify the same cut as the measured contour.
The machine then selects and writes all original forest grafts.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines
open PlanarHom.MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing PlanarityLRRealization
open Set

abbrev RootedBodyRosterProgram.N := BitEncoding.nat
open RootedBodyRosterProgram
abbrev RootedBodyRosterProgram.L := N.list
abbrev RootedBodyRosterProgram.Rows := L.list
abbrev RootedBodyRosterProgram.Root := N.prod N
abbrev RootedBodyRosterProgram.Context := L.prod Rows
abbrev RootedBodyRosterProgram.Edit := N.prod (N.prod L)

/-- Look up the original root row and put the first lead at the
head. For a root with no port the start row is empty. -/
def numberedBodyStartRow (input : List (List ℕ) × (ℕ × ℕ)) : List ℕ :=
  recutBodyRow (input.2.2,input.1[input.2.1]?.getD [])

/-- Computing the numbered body start row is in polynomial time. -/
theorem fp_numberedBodyStartRow : FP (Rows.prod Root) L numberedBodyStartRow := by
  let table := fp_fst Rows Root
  let root := fp_snd Rows Root
  let index := root.comp (fp_fst N N)
  let first := root.comp (fp_snd N N)
  let row := (table.pair index).comp (ColoringEmitter.fp_getD L [])
  exact (first.pair row).comp fp_recutBodyRow

/-- No separate initial word or child table is needed by the paid
forest writer. Both are selected from the original rotation rows. -/
def numberedRootedBodyForestRoster (input : BodyEditContext × (ℕ × ℕ)) : List ℕ × List BodyEdit :=
  numberedBodyForestRoster (input.1,numberedBodyStartRow (input.1.2,input.2))

/-- Computing the rooted body forest roster is in polynomial time. -/
theorem fp_numberedRootedBodyForestRoster : FP (Context.prod Root) (L.prod Edit.list) numberedRootedBodyForestRoster := by
  let context := fp_fst Context Root
  let table := context.comp (fp_snd L Rows)
  let root := fp_snd Context Root
  exact (context.pair ((table.pair root).comp fp_numberedBodyStartRow)).comp fp_numberedBodyForestRoster

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E] [Finite E]
  {D : PlaneDrawing G} {U : V → Set Plane} {R : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)}
  {strip : ∀ e, ExactDrawingEdgeStrip plate e (R e)}

end SymPlGH
