module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainSecond
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePlainSorts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The passed second-leg action of the centre on the first shore at the codes of the cell (Lemma 15.17)

Lemma 15.17 (the comparison reader as the passed partition of the actions of its points),
Lemma 15.17.

At the codes of the cell with the comparison codes on the cut range read on sub-codes (as `centre_plain_sorts`), the
passed second-leg action of the centre, `Σ_k S_Z(k, z) ⊗ (κ L_k)` with `S_Z` the half-passage of the centre through the
first letter and `L_k` the middle action of the probe leg against the included column `k` of the centre, is the plain
combination `Σ_h λ conj(M(z, h))` of the slices of the action of the comparison code by the scaled legs of the chart of
the host letters on the first shore, `M = cellJZCutPushRD` the push-forward along the second position map
(`centre_plain_second_sorts`, from `centre_plain_second` and `openedPointAction_slice_passed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock)
open scoped Kronecker

namespace RNatCell

set_option quotPrecheck false

open scoped Notation.LObjY Notation.XW Notation.JL_scL_etc Notation.cSY Notation.MDL

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (J : Y.JCutCompData) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y ((scL) (.comp j)).K ((scL) (.comp j)).Pw (kc j))

open scoped Notation.HostY Notation.ιP

set_option hygiene false in
local notation "MRDL" => Y.cellJZCutPushRD (JL).Dm (JL).n (JL).h (JL).hs (JL).hE (k := kc 0) (kterm% (Dd 0))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
