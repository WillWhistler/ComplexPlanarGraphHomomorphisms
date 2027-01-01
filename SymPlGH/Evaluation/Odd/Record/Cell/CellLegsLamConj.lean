module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLamNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The charts through `Λ` carry their slot conjugates (Lemma 15.17)

Lemma 15.17.

`Λ` carried to the wire twin of the two probes is an actual idempotent at any component of the fine opening, of which
there is one, so it carries its slot conjugates (`RNatCell.conjNatE_cellLamH_cell`); hence so do the chart of the host
letters through `Λ` (`RNatCell.conjNatE_jHostChartLam_cell`) and `Λ` followed by any chart carrying its slot
conjugates (`RNatCell.conjNatE_lamComp`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY

/-- **`Λ` carried to the wire twin of the two probes carries its slot conjugates.** -/
theorem conjNatE_cellLamH_cell : ConjNatE (Y := Y) ((AlphY).realize Y.cellLamH.hom) :=
  conjNatE_cellLamH Y (SymPlGH.Evaluation.Odd.Fine.FineCut.nonempty _).some

/-- **`Λ` followed by a chart carrying its slot conjugates carries its slot conjugates.** -/
theorem conjNatE_lamComp {H : Detectors.Alpha.AWords (LObjY)} {χ : Y.jRealWord ⊗ Y.jRealWord ⟶ H}
    (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (Y.cellLamH ≫ χ).hom) :=
  conjNatE_homComp _ _ (Y.conjNatE_cellLamH_cell) hχE

end RNatCell

end SymPlGH.Evaluation.Odd.Record
