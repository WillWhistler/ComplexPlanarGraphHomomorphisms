module

public import SymPlGH.Problem.RimBodyScheduleProgram
public import SymPlGH.Problem.Swept.SweptMeasuredBodyIncidenceRows
public import SymPlGH.Core.ScalarCompComm

/-!
# Read the closed old scalars from the same numbered rim-side input

The component program uses all inside site bits, including those
of isolated original owners. It drops precisely the component
keys which occur at an inward cut flag.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines

abbrev N_rimBodyClosedComponentProgram := PlanarHom.Complexity.BitEncoding.nat
abbrev B_rimBodyClosedComponentProgram := PlanarHom.Complexity.BitEncoding.bool
abbrev RimBodyClosedComponentProgram.Tails := (N_rimBodyClosedComponentProgram.prod N_rimBodyClosedComponentProgram).list
open RimBodyClosedComponentProgram

/-- Use the same marked half-edge rows and site bits as the
ordinary rim-side reader. -/
def numberedMarkedClosedBodyComponents (input : MarkedBodyIncidence × (List Bool × List (ℕ × ℕ))) : List ℕ :=
  numberedClosedBodyComponents
    (selectMarkedBodyIncidence input.1,numberedSelectedSites input.2.1,input.2.2)

/-- The closed body components are polynomial-time computable. -/
theorem fp_numberedMarkedClosedBodyComponents :
    FP (markedBodyIncidenceCode.prod (B_rimBodyClosedComponentProgram.list.prod Tails)) N_rimBodyClosedComponentProgram.list numberedMarkedClosedBodyComponents := by
  let body := (fp_fst markedBodyIncidenceCode (B_rimBodyClosedComponentProgram.list.prod Tails)).comp fp_selectMarkedBodyIncidence
  let read := fp_snd markedBodyIncidenceCode (B_rimBodyClosedComponentProgram.list.prod Tails)
  let inside := (read.comp (fp_fst B_rimBodyClosedComponentProgram.list Tails)).comp fp_numberedSelectedSites
  let tails := read.comp (fp_snd B_rimBodyClosedComponentProgram.list Tails)
  exact (body.pair (inside.pair tails)).comp fp_numberedClosedBodyComponents

noncomputable def recodeSideBits :
    Program (List Bool) (List Bool) (listBitEncoding boolBitEncoding) B_rimBodyClosedComponentProgram.list.toFinEncoding := by
  let bit : Program Bool Bool boolBitEncoding B_rimBodyClosedComponentProgram.toFinEncoding :=
    Program.ofPolytime _ _ id
      ((FP.ofLocalProgram (Program.identity boolBitEncoding)).transportOutput (fun _ => rfl))
  exact (PlanarHom.SourceListRecode.program B_rimBodyClosedComponentProgram).comp (mapFramedList bit)

/-- Find the scalar components from the marked half-edges and original
site bits. Isolated sites are retained even when their edge row is empty. -/
noncomputable def markedClosedBodyComponentsProgram :
    Program (MarkedBodyIncidence × (List Bool × List (ℕ × ℕ))) (List ℕ)
      (prodBitEncoding markedBodyIncidenceCode.toFinEncoding
        (prodBitEncoding (listBitEncoding boolBitEncoding) Tails.toFinEncoding)) N_rimBodyClosedComponentProgram.list.toFinEncoding := by
  let rawBits := listBitEncoding boolBitEncoding
  let incidence := markedBodyIncidenceCode.toFinEncoding
  let rawTails := Tails.toFinEncoding
  let body := projectFirst incidence (prodBitEncoding rawBits rawTails)
  let siteAndTail := projectSecond incidence (prodBitEncoding rawBits rawTails)
  let inside := recodeSideBits.comp ((projectFirst rawBits rawTails).comp siteAndTail)
  let tails := (projectSecond rawBits rawTails).comp siteAndTail
  have bodyFP := (FP.ofLocalProgram body).transportOutput (ec := markedBodyIncidenceCode) (fun _ => rfl)
  have siteFP := (FP.ofLocalProgram inside).transportOutput (ec := B_rimBodyClosedComponentProgram.list) (fun _ => rfl)
  have tailsFP := (FP.ofLocalProgram tails).transportOutput (ec := Tails) (fun _ => rfl)
  exact ((bodyFP.pair (siteFP.pair tailsFP)).comp fp_numberedMarkedClosedBodyComponents).toLocalProgram
    N_rimBodyClosedComponentProgram.list.toFinEncoding (fun _ => rfl)

/-- The closed body components program computes the numbered marked closed body components. -/
@[simp] theorem markedClosedBodyComponentsProgram_run (body : MarkedBodyIncidence) (site : List Bool)
    (tails : List (ℕ × ℕ)) :
    markedClosedBodyComponentsProgram.run (body,site,tails) = numberedMarkedClosedBodyComponents (body,site,tails) := by
  change numberedMarkedClosedBodyComponents (body,site.map id,tails) = _
  rw [List.map_id]

/-- Read the scalar components with the exact site bits computed
from the original numbered map. -/
noncomputable def rimBodyClosedComponentsProgram :
    Program (RimBodyInput × List (ℕ × ℕ)) (List ℕ)
      (prodBitEncoding rimBodyInputEncoding Tails.toFinEncoding) N_rimBodyClosedComponentProgram.list.toFinEncoding := by
  let first := projectFirst rimBodyInputEncoding Tails.toFinEncoding
  let tails := projectSecond rimBodyInputEncoding Tails.toFinEncoding
  let body := rimBodyIncidenceProgram.comp first
  let inside := rimBodySiteSidesProgram.comp first
  exact markedClosedBodyComponentsProgram.comp (body.fanout (inside.fanout tails))

/-- The rim closed body components are the numbered marked closed body components of the rim body
    incidence and site sides. -/
@[simp] theorem rimBodyClosedComponentsProgram_run (input : RimBodyInput) (tails : List (ℕ × ℕ)) :
    rimBodyClosedComponentsProgram.run (input,tails) =
      numberedMarkedClosedBodyComponents (rimBodyIncidenceProgram.run input,rimBodySiteSidesProgram.run input,tails) := by
  exact markedClosedBodyComponentsProgram_run _ _ _

end SymPlGH


namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

end PlanarHom.MultiGraph.BodyContour

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Set Kasteleyn BodyContour
open SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B_rimBodyClosedComponentProgram : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B_rimBodyClosedComponentProgram → Set Plane} [Fintype E] [Fintype B_rimBodyClosedComponentProgram]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G) (edges : Fin (Fintype.card E) ≃ E)
  [Finite V] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]

local notation "cutDrawing" => M.cuts.drawing D
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
