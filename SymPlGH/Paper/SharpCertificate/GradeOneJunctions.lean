module

public import SymPlGH.Paper.SharpCertificate.Interfaces
public import SymPlGH.Paper.SharpCertificate.GradeOneRows
public import SymPlGH.Paper.SharpCertificate.GradeOneColumns

/-!
# The junctions of grade one at `h` grades, on both shores

For the phase period `2 h` and residue orders dividing `2 h`, the row strings and the column strings have junctions of
grade one from the string of degree one to the strings of degrees one and `h` (`row_grade_one_junction`,
`column_grade_one_junction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

/-- **The junctions of grade one at `h` grades hold on both shores.** -/
theorem grade_one_junctions : GradeOneJunctions := by
  intro q _ period phasePeriod P₀ R₀ D L T DL DR C E divides twoPower h hpos hph hL hR
  exact ⟨row_grade_one_junction E divides twoPower h hph hpos hL hR,
    column_grade_one_junction E divides twoPower h hph hL hR⟩

end SymPlGH.Decision.Even.Exist
