module

public import SymPlGH.Problem.Numbered.NumberedRimSiteAddresses

/-!
# The measured old body from its numbered boundary and incidence

The program combines the propagated face-side row with literal boundary
sites and isolated positions. It reads the original endpoints of each
half-edge and sends the resulting body and tail rows to the component
insertion schedule.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_numberedRimBodyFromSites := natBitEncoding
abbrev B_numberedRimBodyFromSites := boolBitEncoding
abbrev L_numberedRimBodyFromSites := listBitEncoding N_numberedRimBodyFromSites
abbrev NumberedRimBodyFromSites.Ends := prodBitEncoding N_numberedRimBodyFromSites N_numberedRimBodyFromSites
open NumberedRimBodyFromSites
private abbrev Site := prodBitEncoding B_numberedRimBodyFromSites (prodBitEncoding N_numberedRimBodyFromSites B_numberedRimBodyFromSites)
abbrev NumberedRimBodyFromSites.Rim := prodBitEncoding (prodBitEncoding (prodBitEncoding L_numberedRimBodyFromSites L_numberedRimBodyFromSites) (listBitEncoding B_numberedRimBodyFromSites))
  (listBitEncoding (prodBitEncoding N_numberedRimBodyFromSites B_numberedRimBodyFromSites))
abbrev SiteInput := prodBitEncoding unaryNatBitEncoding rimSiteRowsEncoding
abbrev NumberedRimBodyFromSites.Body := prodBitEncoding SiteInput (listBitEncoding Ends)
abbrev SourceN := PlanarHom.Complexity.BitEncoding.nat
abbrev NumberedRimBodyFromSites.Flags := (SourceN.prod SourceN).list.toFinEncoding
abbrev Output_numberedRimBodyFromSites := (SourceN.prod (SourceN.prod SourceN.list)).list.toFinEncoding

/-- The input of the rim body reconstruction: the numbered boundary rows, flags and incidence
    records of the old body. -/
abbrev NumberedRimBodySiteInput :=
  ((((List ℕ × List ℕ) × List Bool) × List (ℕ × Bool)) ×
    ((ℕ × RimSiteRows) × List (ℕ × ℕ))) × List (ℕ × ℕ)

/-- The bit encoding of `NumberedRimBodySiteInput`. -/
abbrev numberedRimBodySiteInputEncoding : BitEncoding NumberedRimBodySiteInput :=
  prodBitEncoding (prodBitEncoding Rim Body) Flags

/-- Build the site references and component schedule in one program. -/
noncomputable def numberedRimBodyFromSitesProgram :
    Program NumberedRimBodySiteInput (List BodyEdit) numberedRimBodySiteInputEncoding Output_numberedRimBodyFromSites := by
  let packet := projectFirst (prodBitEncoding Rim Body) Flags
  let rim := (projectFirst Rim Body).comp packet
  let placed := (projectSecond Rim Body).comp packet
  let sites := numberedRimSiteAddressesProgram.comp ((projectFirst SiteInput (listBitEncoding Ends)).comp placed)
  let edges := (projectSecond SiteInput (listBitEncoding Ends)).comp placed
  let schedule := rim.fanout (sites.fanout edges)
  exact rimBodyScheduleProgram.comp (schedule.fanout (projectSecond (prodBitEncoding Rim Body) Flags))

/-- The rim body program runs the rim body schedule on the input with its sites replaced by their
    numbered site addresses. -/
@[simp] theorem numberedRimBodyFromSitesProgram_run (input : NumberedRimBodySiteInput) :
    numberedRimBodyFromSitesProgram.run input = rimBodyScheduleProgram.run
      ((input.1.1,numberedRimSiteAddressesProgram.run input.1.2.1,input.1.2.2),input.2) := rfl

end SymPlGH

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH PlaneDrawing Set Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G) (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (rimRead : c.rim D = frontier (homeomorphicClosedDisk W))
  (code : MapCode) (well : code.WellFormed) (number : Dart E ≃ Fin code.dartCount)
  {n : ℕ} (site : V ≃ Fin n)

end PlanarHom.MultiGraph.DirectedSimpleCycle
