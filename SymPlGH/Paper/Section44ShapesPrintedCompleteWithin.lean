module

public import SymPlGH.Paper.Section44WithinBoundsTest
public import SymPlGH.Paper.Section44WithinVB1Witness

/-!
# Theorem 44.4: completeness within the bounds

Theorem 44.4 (shapes): "if the matrix has finite type, some valid shape of the list has, completed, a true sentence.
The list consists of the valid shapes within the bounds of rows 13 to 26 of Table 45.bounds, in the sense of
Section 41.4, *Within the bounds*."

A certificate is within the printed rows exactly when its completion is (`printedRowsCert_fill`). The certificate
of the proof of Theorem 44.4 meets rule (VB1) (`theorem44ShapesPrinted_complete_vb1`) and every grading part meets
rule (VB5) (`reductionsVB5`); together they give completeness within the bounds
(`theorem44ShapesPrinted_complete_within`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.RealTest

/-! ### Completeness within the bounds -/

/-- **Theorem 44.4, completeness within the bounds**: at every code of the sorted odd branch denoting a sheet of
finite type, some shape within the bounds (rows 13 to 26 of Table 45.bounds with (VB2) to (VB4), (VB1) and (VB5) of
Section 41.4) is valid and has, completed, a true sentence at the described numbers. -/
theorem theorem44ShapesPrinted_complete_within :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : Shape × GPart × PrimCert, PrintedWithin c x ∧
        oddSpecP.valid c (oddSpecP.fill x) = true ∧ (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L) := by
  intro c S L hb hd hS hf hL
  obtain ⟨x, hR, hW, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1 c S L hb hd hS hf hL
  exact ⟨x, ⟨(printedRowsCert_fill x).1 hR, hW, reductionsVB5 _⟩, hv, hs⟩

end SymPlGH.Paper.PrintedRows
