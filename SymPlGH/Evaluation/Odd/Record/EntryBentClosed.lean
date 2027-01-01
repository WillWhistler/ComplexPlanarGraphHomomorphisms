module

public import SymPlGH.Evaluation.Odd.Record.EntryBentNeutral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises

/-!
# The cell premises and the corner data at every record frame from the cell's own codes

See Section 15.

Every placement of the codes of the verification component at a cell is that of the cell's own codes
(`rnatBentCells_of_own`), and cell premises with positions and carriers at every corner and the projection rule on the
words of wire letters have the block densities at every corner (`rnatBentInputs_of_cells`). So the cell premises at
the cell's own codes give the premises and the corner data at every record frame (`rnatBentInputs_of_own`); with
`rnatBentCellsOwn_of_data`, from the data of the host of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The cell premises and the corner data at every record frame from those at the cell's own codes**
(Section 15). -/
theorem rnatBentInputs_of_own (h : RNatBentCellsOwn) : RNatBentInputs :=
  rnatBentInputs_of_cells (rnatBentCells_of_own h)

/-- **The complete entries from the cells at the class corners** (Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24,
Theorem 15.20): cell premises with the member laws, positions and carriers at the class corners and the projection
rule on
the words of wire letters have the block densities at every class corner (`BentCellPremises.cornerDensitiesMem_of`),
so the route entry at the class corners (`RNatEntryBentMem`) gives `RNatEntry`. -/
theorem rnatEntry_of_bentCellsMemClosed (hroute : RNatEntryBentMem) (hB : RNatBentCellsMem) : RNatEntry := by
  refine rnatEntry_of_bentPremisesMem hroute ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hatoms hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    hB C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  exact ⟨Mb, ⟨B.bentPremisesMem rd hδ hav hsupp hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hav hsupp hatoms hMb hV hT hcr hcl hS hw)⟩⟩

end SymPlGH.Evaluation.Odd.Record
