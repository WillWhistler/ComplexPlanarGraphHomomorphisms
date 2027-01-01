module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCodeCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRowsWhole

/-!
# The relative unit of the copied pair on the comparison codes on a sub-code (Lemma 15.17)

Lemma 15.17 (`RelLeft`), Lemma 15.17 (sub-codes), Lemma 15.17.

At the codes of the cell with the comparison codes on a sub-code (`sortsLeftD` at any `CellDiagData`), the opened
isometry of the comparison code is the opened isometry of the code on its range times the isometry `v` of the
sub-code (`diag_emb_eq`). When the range `v vᴴ` of the sub-code is kept by the left multiplication `L_(e_p)` by the
scaled relative unit at the pin `p`, the compression `vᴴ L_(e_p) v` (`diagRelUnit`) satisfies `E (vᴴ L_(e_p) v) = Π_p E`
(`diag_emb_mul_relUnit_apply`, `sortsLeftD_relUnit_rows`), so the middle actions of the scaled legs of the chart of
the host letters are supported on it (`sortsLeftD_middle_rowSupport`). The condition is necessary: any `P` with
`E P = Π_p E` is `Eᴴ Π_p E` (`relCut_eq_compress`), so `Π_p` keeps the range of `E`; the pin-summed copy is not kept
(`pinSumCopy_pointProj_not_invariant`). On the whole range (`CellDiagData.ofWhole`, `v = 1`) the condition holds
(`ofWhole_relUnit_keep`), and the compression is the relative unit itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

set_option quotPrecheck false
set_option hygiene false in
local notation "DtS" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
