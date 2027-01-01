module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartLam
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart through `Λ` meets the premises of the junction cut on its legs (Lemma 15.17)

Lemma 15.17.

The chart `χΛ = Λ_H ≫ χ_W` of the host letters through `Λ` (`jHostChartLam`) is fixed by the position of the cell at
its output, since `χ_W` is (`jHostChartLam_lact`, `realize_jHostChartLam_lact`); its source `H H` lies in the wire
words (`jRealWord_pair_wire`); it is actual, so its legs are (`cellLegL_actual`, `cellLegR_actual`), and its left leg
reads only at the copied point pair (`cellLegL_cut`). These are the premises of `cellPinAct_legR_cut` at `χΛ`
(`jHostChartLam_legCutPremises`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

/-- **The chart through `Λ` is fixed by the position of the cell on `W Wᵛ`.** -/
theorem jHostChartLam_lact : (Y.jHostChartLam).hom ≫ lact (PosEY) _ = (Y.jHostChartLam).hom :=
  (Category.assoc _ _ _).trans (congrArg ((Y.cellLamH).hom ≫ ·) (jHostChartW_lact Y))

/-- **The realization of the chart through `Λ` is fixed by the position of the cell**: the premise `hzχ` of
`cellPinAct_legR_cut` at `χΛ`. -/
theorem realize_jHostChartLam_lact :
    (AlphY).realize (Y.jHostChartLam).hom ≫ lact (PosEY) _ = (AlphY).realize (Y.jHostChartLam).hom :=
  ((AlphY).realize_comp_lact (Y.jHostChartLam).hom (PosEY)).symm.trans
    (congrArg (AlphY).realize (jHostChartLam_lact Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
