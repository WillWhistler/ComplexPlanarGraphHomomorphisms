module

public import SymPlGH.Paper.Section44ShapesPrintedSound
public import SymPlGH.Paper.Section44WithinVB1Witness

/-!
# Theorem 44.4 with the printed list: completeness

At every code of the sorted odd branch denoting a sheet of finite type, some certificate is within the printed rows
13 to 26 and rule (VB1), valid, and has a true completed sentence (`theorem44ShapesPrinted_complete_vb1`); in
particular it is within the printed rows, which gives completeness (`theorem44ShapesPrinted_complete`) and with
soundness the statement of Theorem 44.4 with the printed list (`theorem44ShapesPrinted`).
-/
@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair

/-- **Theorem 44.4 with the printed list, completeness**: at every code of the sorted odd branch denoting a sheet
of finite type, some certificate within the printed rows 13 to 26 is valid and its completed sentence holds at the
described numbers. -/
theorem theorem44ShapesPrinted_complete :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x : Shape × GPart × PrimCert, PrintedRowsCert (oddSpecP.fill x) ∧
        oddSpecP.valid c (oddSpecP.fill x) = true ∧ (oddSpecP.sent c (oddSpecP.fill x)).Holds (envOf L) := by
  intro c S L hb hd hS hf hL
  obtain ⟨x, hR, -, hv, hs⟩ := theorem44ShapesPrinted_complete_vb1 c S L hb hd hS hf hL
  exact ⟨x, hR, hv, hs⟩

/-- **Theorem 44.4 with the printed list**: soundness and completeness of the list of the valid certificates
within the printed rows 13 to 26 of Table 45.bounds. -/
theorem theorem44ShapesPrinted : Theorem44ShapesPrinted :=
  ⟨theorem44ShapesPrinted_sound, theorem44ShapesPrinted_complete⟩

end SymPlGH.Paper.PrintedRows
