module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the host letters through the crossed-commutant projection (Lemma 15.17)

Lemma 15.17 (the projection `Λ` onto the crossed commutant `L`), Lemma 15.17 (`J` lies in the
range of `Λ ⊗ Λ`), Lemma 15.17 (the legs of `J` act by the right action on `Sᵛ` and the left action on `S`).

At the cell (`RNatCell`), with `I` the realization of the two probes in their wire twin `H = (Wᵛ W Wᵛ W)²`:

* `cellLamH`: **`Λ` carried to the wire twin**, `I^* Λ I`;
* `jHostChartLam`: **the chart of the host letters through `Λ`**, `cellLamH ≫ jHostChartW`, actual
  (`jHostChartLam_actual`); it is `I^* Λ` followed by the chart on the probe letters (`jHostChartLam_hom`);
* `cellLegR_comp`, `cellLegL_comp`: the legs of `f ≫ χ` are the legs of `χ` after `f` beside the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF Notation.LamPY
  Notation.IY

/-- **`Λ` carried to the wire twin of the two probes**: `I^* Λ I`, `I` the realization of the two probes. -/
def cellLamH : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord :=
  (AWY).adjoint (IY) ≫ (LamPY) ≫ (IY)

/-- **The chart of the host letters through `Λ`** on the wire twin of the two probes. -/
def jHostChartLam : Y.jRealWord ⊗ Y.jRealWord ⟶ cellW Y ⊗ cellWv Y :=
  Y.cellLamH ≫ Y.jHostChartW

/-- The crossed-commutant projection on the host is actual. -/
theorem cellLamH_actual : (Y.cellLamH).hom ∈ (EActY).actual := by
  have hI : (IY).hom ∈ (EActY).actual :=
    tensor_actual ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual
  exact (EActY).comp_mem ((EActY).adjoint_mem hI) ((EActY).comp_mem (cellLambdaW_actual_Y Y) hI)

variable {Y}

/-- **The right leg of `f ≫ χ`** is the right leg of `χ` after `f` beside `Wᵛ`. -/
theorem cellLegR_comp {H H' : Detectors.Alpha.AWords (LObjY)} (f : H' ⟶ H) (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    cellLegR Y (f ≫ χ) = (cellWv Y ◁ f) ≫ cellLegR Y χ := by
  unfold cellLegR
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The left leg of `f ≫ χ`** is the left leg of `χ` after `f` beside `W`. -/
theorem cellLegL_comp {H H' : Detectors.Alpha.AWords (LObjY)} (f : H' ⟶ H) (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    cellLegL Y (f ≫ χ) = (f ▷ cellW Y) ≫ cellLegL Y χ := by
  unfold cellLegL
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
