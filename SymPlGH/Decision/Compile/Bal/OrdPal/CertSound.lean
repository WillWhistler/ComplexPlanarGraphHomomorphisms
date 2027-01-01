module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertRows
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp
public import SymPlGH.Decision.Compile.Bal.RowsSpan

/-!
# Soundness of the ordinary branch in row form

Theorem 43.4: with the further identities `ordMore` (computable,
`ordMore_computable`), the span of the listed terms at the tested words holds at every passing certificate
(`ordRowsHS`, the decoded span at the blocks of Lemma 43.2), the row data of every passing certificate hold
(`ordCertRows_more`), and the branch is sound (`ordOdd_branchSound_more`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **The span of the listed terms at the tested words of passing ordinary certificates** (the decoded span at the
blocks of Lemma 43.2). -/
theorem ordRowsHSAt : OrdRowsHSAt pf (ordMore_computableAt pf) := by
  intro q P c s L A M Dt _ _ _ hv hLits hExtra hAct hSym hDt hck lay hlay
  have hva : rowsValidAt (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)) c s lay = true := by
    unfold rowsValid at hv
    rw [hlay] at hv
    exact hv
  simp only [rowsValidAt, layoutOK, Bool.and_eq_true] at hva
  obtain ⟨⟨⟨⟨-, hbas⟩, -⟩, hblk⟩, -⟩ := hva
  refine RowsRd.rowsHS_of_blk hDt hck hExtra hAct hSym hLits hbas hblk ((ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)).pairs c)
    (testSpan M (rowsTests (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf)) c s)) fun t ht h hh => ?_
  refine ⟨t, ?_, h, hh, rfl⟩
  unfold rowsTests
  rw [hlay]
  exact ht

/-- **The row data of passing ordinary certificates** with the further identities `ordMore`. -/
theorem ordCertRows_moreAt : OrdCertRowsAt pf (ordMoreAt pf) (ordMore_computableAt pf) :=
  ordCertRowsAt pf (ordMore_computableAt pf) (ordRowsHSAt pf)

/-- `ordCertRows_moreAt` at the period of the procedure. -/
theorem ordCertRows_more : OrdCertRows ordMore ordMore_computable :=
  ordCertRows_moreAt codePeriod

/-- **Soundness of the ordinary branch with a nonzero odd moment** (Theorem 43.4). -/
theorem ordOdd_branchSound_moreAt (spec : Branch → BranchSpec)
    (hspec : spec .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) :
    BranchSound SymPlGH.Decision.Branch.branchOf spec .ordinaryOdd :=
  ordOdd_branchSound_of_HSAt pf (ordMore_computableAt pf) spec hspec (ordRowsHSAt pf)

/-- `ordOdd_branchSound_moreAt` at the period of the procedure. -/
theorem ordOdd_branchSound_more (spec : Branch → BranchSpec)
    (hspec : spec .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable)) :
    BranchSound SymPlGH.Decision.Branch.branchOf spec .ordinaryOdd :=
  ordOdd_branchSound_moreAt codePeriod (spec := spec) (hspec := hspec)

end SymPlGH.Decision.Compile.Bal.OrdPal
