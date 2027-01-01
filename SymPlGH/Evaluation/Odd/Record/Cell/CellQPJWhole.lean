module

public import SymPlGH.Evaluation.Odd.Record.HeadCutRowSubCode

/-!
# The middle actions of the comparison codes of the whole bundle are supported on the copied relative unit

Lemma 15.17 (`RelLeft`), Lemma 15.17 (the whole bundle), Lemma 15.17.

At the codes of the cell with the comparison codes on the whole bundle (`sortsLeftD` at `CellDiagData.ofWhole`), the
range of each comparison code is its whole range, which the left multiplication by the scaled relative unit of the
copied pair keeps (`ofWhole_relUnit_keep`). So the middle actions of the scaled legs of the chart of the host letters
are supported on the compressed relative unit of the copied pair (`sortsLeftD_whole_middle_rowSupport`): the premise
`hQPJ` of `composite_rightMet_places_of_cancel` with `P^J = sortsLeftDRelUnit` at `t₀`.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

set_option quotPrecheck false
set_option hygiene false in
local notation "kcW" => (fun j : Fin 2 => (sc (RNatSort.comp j)).K.code.P.rank)

set_option hygiene false in
local notation "DdW" => (fun j : Fin 2 => CellDiagData.ofWhole (sc (RNatSort.comp j)).Hd)

set_option hygiene false in
local notation "DtW" => (cellCodes Y (Y.sortsLeftD hper sc kcW DdW))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
