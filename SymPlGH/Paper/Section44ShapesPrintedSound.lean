module

public import SymPlGH.Paper.Section44PrintedRows

/-!
# Theorem 44.4 with the printed list: soundness

The soundness half of `Theorem44ShapesPrinted`: a valid certificate of the sorted odd branch whose
completed sentence holds at the described numbers gives finite type, whatever its rows; in
particular for the certificates within the printed rows 13 to 26 (`theorem44ShapesPrinted_sound`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest

/-- **Theorem 44.4 with the printed list, soundness**: at every code of the sorted odd branch denoting
a sheet, a valid certificate within the printed rows whose completed sentence holds at the described
numbers gives finite type. -/
theorem theorem44ShapesPrinted_sound :
    ∀ (c : SheetCode) (S : EdgeProblem) (x : Shape × GPart × PrimCert) (L : List ℝ),
      branchOf c = .sortedOdd → Denotes c S → S.IsSheet → PrimaryDataOf S → Described c S L →
      oddSpecP.valid c x = true → PrintedRowsCert x →
      (oddSpecP.sent c x).Holds (envOf L) → S.FRT :=
  fun c S x L hb hd hS hP hD hv _ hs => oddGSpec_soundBP _ _ (fun _ => oddSpecP) rfl c S x L hb hd hS hP hD hv hs

end SymPlGH.Paper.PrintedRows
