module

public import SymPlGH.Problem.GeneratedMeasuredForest
public import SymPlGH.Problem.Numbered.NumberedBodyTreeProgram
public import PlanarHom.RadialPottsMachinePrimitives
public import PlanarHom.FisherExpansionMachines

/-!
# Read original owner sites from the measured body grafts

The port at each recorded cut identifies the child on the other
end of that same original occurrence. A root followed by these
children reads each old owner exactly once in the order of sewing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines PlanarHom.RadialPotts.Numeric
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization

abbrev N_numberedBodyOwnerSites := BitEncoding.nat
abbrev NumberedBodyOwnerSites.Row := N_numberedBodyOwnerSites.list
open NumberedBodyOwnerSites
abbrev NumberedBodyOwnerSites.Ed := N_numberedBodyOwnerSites.prod (N_numberedBodyOwnerSites.prod Row)
abbrev NumberedBodyOwnerSites.Marks := (BitEncoding.bool.prod (N_numberedBodyOwnerSites.prod N_numberedBodyOwnerSites)).list
abbrev NumberedBodyOwnerSites.Data := Marks.prod (Row.prod Ed.list)

/-- Read the owner of the far end of the original directed port. -/
def numberedBodyPortHead (data : List BodyEdgeMark × ℕ) : ℕ :=
  let ends := (data.1.getD (data.2 / 2) (false,(0,0))).2
  if data.2 % 2 = 1 then ends.2 else ends.1

private theorem fp_numberedBodyPortHead : FP (Marks.prod N_numberedBodyOwnerSites) N_numberedBodyOwnerSites numberedBodyPortHead := by
  let input := Marks.prod N_numberedBodyOwnerSites
  let number := fp_snd Marks N_numberedBodyOwnerSites
  let edge := fp_div number (fp_const input N_numberedBodyOwnerSites 2)
  let side := fp_mod number (fp_const input N_numberedBodyOwnerSites 2)
  let row := ((fp_fst Marks N_numberedBodyOwnerSites).pair edge).comp
    (PlanarHom.FisherCodeMachines.fp_getD (BitEncoding.bool.prod (N_numberedBodyOwnerSites.prod N_numberedBodyOwnerSites)) (false,(0,0)))
  let ends := row.comp (fp_snd BitEncoding.bool (N_numberedBodyOwnerSites.prod N_numberedBodyOwnerSites))
  exact (fp_eq side (fp_const input N_numberedBodyOwnerSites 1)).ite (ends.comp (fp_snd N_numberedBodyOwnerSites N_numberedBodyOwnerSites)) (ends.comp (fp_fst N_numberedBodyOwnerSites N_numberedBodyOwnerSites))

/-- The input of the owner site reader. -/
abbrev NumberedBodyGraftSitesInput := List BodyEdgeMark × (List ℕ × List BodyEdit)

/-- The bit encoding of `NumberedBodyGraftSitesInput`. -/
abbrev numberedBodyGraftSitesBits : SymPlGH.BitEncoding NumberedBodyGraftSitesInput := Data.toFinEncoding

def graftSiteAt (input : NumberedBodyGraftSitesInput × ℕ) : ℕ :=
  let contour := writeBodyRosterSequence (input.1.2.1,input.1.2.2.take input.2)
  let edit := input.1.2.2.getD input.2 (0,0,[])
  numberedBodyPortHead (input.1.1,contour.getD edit.1 0)

/-- Each cut is read after precisely the preceding grafts have
been executed, so a child introduced by an earlier graft can
supply the next original directed edge. -/
def numberedBodyGraftSites (input : NumberedBodyGraftSitesInput) : List ℕ :=
  (List.range input.2.2.length).map fun i => graftSiteAt (input,i)

theorem fp_numberedBodyGraftSites :
    FP Data Row numberedBodyGraftSites := by
  let tail := fp_snd Marks (Row.prod Ed.list)
  have count := (tail.comp (fp_snd Row Ed.list)).comp (ListUnaryLengthMachine.fp_length Ed)
  apply fp_rangeMap (eb := N_numberedBodyOwnerSites) count graftSiteAt
  let data := fp_fst Data BitEncoding.unaryNat
  let index := fp_snd Data BitEncoding.unaryNat
  let binary := index.comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  let request := data.comp tail
  let edits := request.comp (fp_snd Row Ed.list)
  let previous := (binary.pair edits).comp (PositiveBlockProgram.fp_take Ed (0,0,[]))
  let current := ((request.comp (fp_fst Row Ed.list)).pair previous).comp fp_writeBodyRosterSequence
  let edit := (edits.pair binary).comp (PlanarHom.FisherCodeMachines.fp_getD Ed (0,0,[]))
  let port := fp_natGetD current (edit.comp (fp_fst N_numberedBodyOwnerSites (N_numberedBodyOwnerSites.prod Row)))
  exact ((data.comp (fp_fst Marks (Row.prod Ed.list))).pair port).comp fp_numberedBodyPortHead

/-- Recover the selected owner sites using only the real edge
rows and the original measured graft word. The number of prefix
reads is the number of recorded grafts. -/
def numberedBodyGraftSitesProgram :
    Program NumberedBodyGraftSitesInput (List ℕ) numberedBodyGraftSitesBits Row.toFinEncoding :=
  Program.ofPolytime _ _ numberedBodyGraftSites fp_numberedBodyGraftSites

/-- The graft sites program computes the numbered body graft sites. -/
@[simp] theorem numberedBodyGraftSitesProgram_run (input : NumberedBodyGraftSitesInput) :
    numberedBodyGraftSitesProgram.run input = numberedBodyGraftSites input := rfl

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]
  {D : PlaneDrawing G} {U : V → Set Plane} {W : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)} {strip : ∀ e, ExactDrawingEdgeStrip plate e (W e)}
  {number : E ↪ ℕ} {rotation : RotationRows G} {T part : SelectedSubgraph G}
  {word final : List (Dart E)} {edits : List BodyEdit}

end SymPlGH
