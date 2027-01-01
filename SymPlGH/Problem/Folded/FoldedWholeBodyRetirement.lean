module

public import SymPlGH.Problem.Folded.FoldedMeasuredOwnerNames
public import SymPlGH.Problem.Rational.RationalRimBodySiteSides

/-!
# Read all retired physical owners on the measured rim

The rational rim scan locates every site, including isolated owners.
Read its original site prefix to retire all interior owners in their
original numbering, across components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_foldedWholeBodyRetirement := natBitEncoding
abbrev FoldedWholeBodyRetirement.Names := listBitEncoding N_foldedWholeBodyRetirement
open FoldedWholeBodyRetirement
abbrev Flag_foldedWholeBodyRetirement := boolBitEncoding
abbrev Flags_foldedWholeBodyRetirement := listBitEncoding Flag_foldedWholeBodyRetirement
abbrev FoldedWholeBodyRetirement.O := optionBitEncoding N_foldedWholeBodyRetirement
abbrev Input_foldedWholeBodyRetirement := prodBitEncoding rationalRimBodyInputEncoding Names

def foldedInteriorOwnerRow :
    Program (List Bool × (ℕ × ℕ)) (Option ℕ) (prodBitEncoding Flags_foldedWholeBodyRetirement (prodBitEncoding N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement)) O := by
  let name := projectSecond Flags_foldedWholeBodyRetirement (prodBitEncoding N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement)
  let slot := (projectFirst N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement).comp name
  let side := (selectFramedListGetD Flag_foldedWholeBodyRetirement false).comp
    (slot.fanout (projectFirst Flags_foldedWholeBodyRetirement (prodBitEncoding N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement)))
  let occupied := (optionSome N_foldedWholeBodyRetirement).comp ((projectSecond N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement).comp name)
  exact (selectByBool O).comp (side.fanout (occupied.fanout
    (constant (prodBitEncoding Flags_foldedWholeBodyRetirement (prodBitEncoding N_foldedWholeBodyRetirement N_foldedWholeBodyRetirement)) O none)))

private theorem foldedInteriorOwnerRow_run (flags : List Bool) (i name : ℕ) :
    foldedInteriorOwnerRow.run (flags,i,name) = if flags[i]?.getD false then some name else none := by
  simp only [foldedInteriorOwnerRow,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,selectFramedListGetD_run,optionSome_run,selectByBool_run,constant_run]

/-- Retire every original site marked interior, including isolated owners. -/
def foldedWholeBodyRetiredOwnerNamesFromSidesProgram :
    Program (List Bool × List ℕ) (List ℕ) (prodBitEncoding Flags_foldedWholeBodyRetirement Names) Names :=
  (compactOptionFramedList N_foldedWholeBodyRetirement 0).comp (indexedRetainedWordRow foldedInteriorOwnerRow)

/-- The retired owner names are the site names at the positions whose flag is `true`, with missing
    flags read as `false`. -/
theorem foldedWholeBodyRetiredOwnerNamesFromSidesProgram_run (flags : List Bool) (sites : List ℕ) :
    foldedWholeBodyRetiredOwnerNamesFromSidesProgram.run (flags,sites) =
      (sites.mapIdx (fun i name => if flags[i]?.getD false then some name else none)).filterMap id := by
  simp only [foldedWholeBodyRetiredOwnerNamesFromSidesProgram,Program.comp_run,compactOptionFramedList_run,
    indexedRetainedWordRow_run,foldedInteriorOwnerRow_run]

/-- Use the measured site-side column to retire the original owners
of the whole body. Auxiliary cup names are outside this prefix. -/
def foldedWholeBodyRetiredOwnerNamesProgram : Program (RationalRimBodyInput × List ℕ) (List ℕ) Input_foldedWholeBodyRetirement Names :=
  foldedWholeBodyRetiredOwnerNamesFromSidesProgram.comp
    ((rationalRimBodySiteSidesProgram.comp (projectFirst rationalRimBodyInputEncoding Names)).fanout
      (projectSecond rationalRimBodyInputEncoding Names))

/-- The retired owner names are the site names at the positions whose rim body site side flag is
    `true`, with missing flags read as `false`. -/
theorem foldedWholeBodyRetiredOwnerNamesProgram_run (input : RationalRimBodyInput) (sites : List ℕ) :
    let flags := rationalRimBodySiteSidesProgram.run input
    foldedWholeBodyRetiredOwnerNamesProgram.run (input,sites) =
      (sites.mapIdx (fun i name => if flags[i]?.getD false then some name else none)).filterMap id :=
  foldedWholeBodyRetiredOwnerNamesFromSidesProgram_run _ _

end SymPlGH.Record

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record Kasteleyn Set PlaneDrawing

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {oldChart : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : oldChart.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "Degree" => n+Nat.card M.cuts.Cut+Nat.card M.cuts.Piece
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "oldBody" => PlaneDrawing.sweptRegionBody (M.cuts.drawing D) W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
