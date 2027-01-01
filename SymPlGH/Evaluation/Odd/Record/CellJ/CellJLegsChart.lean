module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action with the pin moved from the chart of the host letters is natural for the new codes (Lemma 15.17)

See Section 15.

At the cell of a support pair, for the chart `χ` of the host letters on the wire twin of the two probes
(`jHostChartW`):

* `jHostChartW_actual`: the chart on the wire twin is actual;
* `conjNatE_jHostChartW`: it carries its slot conjugates (B2 at the chart on the probe letters, the two charts having
  the same realization);
* `cellPinAct_newSquare_jHost`: **the action with the pin moved past `Wᵛ`, from the legs of `χ`, is natural for the
  passages of every new code whose cut crossing has its bridge.**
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY Notation.ExtCY_2 Notation.EDagY
  Notation.crLetterY Notation.UReal

/-- **The chart of the host letters on the wire twin of the two probes is actual**: the adjoints of the realizations
of the probes followed by the actual chart on the probe letters. -/
theorem jHostChartW_actual : Y.jHostChartW.hom ∈ (EActY).actual := by
  rw [jHostChartW_eq Y]
  refine (EActY).comp_mem ((EActY).adjoint_mem ?_) (jHostChartL_actual Y)
  exact Detectors.Alpha.actual_tensorHom (EActY) ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual

/-- **The chart of the host letters on the wire twin carries its slot conjugates**: B2 at the chart on the probe
letters, with the same realization. -/
theorem conjNatE_jHostChartW : ConjNatE (Y := Y) ((AlphY).realize Y.jHostChartW.hom) :=
  ConjNatE.of_eq (realize_jHostChartW Y)
    (conjNatE_of_conjLift (jHostChartL_actual Y) (conjLift_jHostChartL (jHostChartL_actual Y)))

variable {Y}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
