module

public import SymPlGH.Problem.RimBodyScheduleProgram
public import SymPlGH.Problem.Measured.MeasuredRimFaceSides
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Choose each site read from the actual incidence row

The boundary-site row marks literal sites on the rim. At another site
with an incident dart, its first incidence reads the site's side. The
remaining sites are isolated, and use the separately placed positions.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured

abbrev N_numberedRimSiteAddresses := natBitEncoding
abbrev B_numberedRimSiteAddresses := boolBitEncoding
abbrev L_numberedRimSiteAddresses := listBitEncoding N_numberedRimSiteAddresses
abbrev NumberedRimSiteAddresses.Ref := prodBitEncoding B_numberedRimSiteAddresses (prodBitEncoding N_numberedRimSiteAddresses B_numberedRimSiteAddresses)
open NumberedRimSiteAddresses
/-- The bit encoding of the rim site rows, as a list paired with two lists. -/
abbrev rimSiteRowsEncoding := prodBitEncoding L_numberedRimSiteAddresses (prodBitEncoding L_numberedRimSiteAddresses L_numberedRimSiteAddresses)
abbrev Rows_numberedRimSiteAddresses := rimSiteRowsEncoding

/-- The boundary sites, the tail site of each numbered dart, and the
isolated sites inside the swept rim. -/
abbrev RimSiteRows := List ℕ × (List ℕ × List ℕ)

/-- The address of a site read from the incidence rows: `(false, 0, false)` for a site of the first
    row, `(true, i, false)` for a site at position `i` of the dart row, and otherwise `(false, 0,
    b)` with `b` recording membership in the last row. -/
def numberedRimSiteAddress (rows : RimSiteRows) (site : ℕ) : RimSiteAddress :=
  let dart := rows.2.1.idxOf site
  if site ∈ rows.1 then (false,0,false)
  else if dart < rows.2.1.length then (true,dart,false)
  else (false,0,decide (site ∈ rows.2.2))

noncomputable def rimSiteAddressProgram :
    Program (RimSiteRows × ℕ) RimSiteAddress (prodBitEncoding Rows_numberedRimSiteAddresses N_numberedRimSiteAddresses) Ref := by
  let input := prodBitEncoding Rows_numberedRimSiteAddresses N_numberedRimSiteAddresses
  let rows := projectFirst Rows_numberedRimSiteAddresses N_numberedRimSiteAddresses
  let site := projectSecond Rows_numberedRimSiteAddresses N_numberedRimSiteAddresses
  let remainder := (projectSecond L_numberedRimSiteAddresses (prodBitEncoding L_numberedRimSiteAddresses L_numberedRimSiteAddresses)).comp rows
  let boundary := numericRowMemberProgram.comp (site.fanout ((projectFirst L_numberedRimSiteAddresses _).comp rows))
  let tails := (projectFirst L_numberedRimSiteAddresses L_numberedRimSiteAddresses).comp remainder
  let isolated := numericRowMemberProgram.comp (site.fanout ((projectSecond L_numberedRimSiteAddresses L_numberedRimSiteAddresses).comp remainder))
  let dart := (firstIndexFramedList N_numberedRimSiteAddresses).comp (site.fanout tails)
  let existsDart := lessThan.comp (dart.fanout ((lengthFramedList N_numberedRimSiteAddresses).comp tails))
  let direct := constant input B_numberedRimSiteAddresses false
  let hasDart := (constant input B_numberedRimSiteAddresses true).fanout (dart.fanout direct)
  let noDart := direct.fanout ((constant input N_numberedRimSiteAddresses 0).fanout isolated)
  let ordinary := (selectByBool Ref).comp (existsDart.fanout (hasDart.fanout noDart))
  exact (selectByBool Ref).comp (boundary.fanout ((constant input Ref (false,0,false)).fanout ordinary))

@[simp] theorem rimSiteAddressProgram_run (rows : RimSiteRows) (site : ℕ) :
    rimSiteAddressProgram.run (rows,site) = numberedRimSiteAddress rows site := by
  simp [rimSiteAddressProgram,numberedRimSiteAddress]

/-- Print all site addresses, including isolated sites in the unary census. -/
noncomputable def numberedRimSiteAddressesProgram :
    Program (ℕ × RimSiteRows) (List RimSiteAddress) (prodBitEncoding unaryNatBitEncoding Rows_numberedRimSiteAddresses)
      (listBitEncoding Ref) := by
  let count := projectFirst unaryNatBitEncoding Rows_numberedRimSiteAddresses
  let rows := projectSecond unaryNatBitEncoding Rows_numberedRimSiteAddresses
  exact (retainedWordRow rimSiteAddressProgram).comp (rows.fanout (unaryRange.comp count))

/-- The rim site addresses program lists the rim site address of each of the first `n` sites. -/
@[simp] theorem numberedRimSiteAddressesProgram_run (n : ℕ) (rows : RimSiteRows) :
    numberedRimSiteAddressesProgram.run (n,rows) = List.ofFn (fun site : Fin n => numberedRimSiteAddress rows site.val) := by
  simp only [numberedRimSiteAddressesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,unaryRange_run,retainedWordRow_run,rimSiteAddressProgram_run]
  rw [List.ofFn_eq_map,← List.map_coe_finRange_eq_range,List.map_map]
  rfl

end SymPlGH

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open SymPlGH.Source SymPlGH Kasteleyn PlaneDrawing Set
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G)
  (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (rimRead : c.rim D = frontier (homeomorphicClosedDisk W))
  (code : MapCode) (number : Dart E ≃ Fin code.dartCount)
  {n : ℕ} (site : V ≃ Fin n)

end PlanarHom.MultiGraph.DirectedSimpleCycle
