module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChart
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the host letters of the cell on the wire twin of the two probes (Section 15)

Lemma 15.17 (act on `Wᵛ e` and `eW` in the middle by the C-actions), Section 15 (the realization of each probe in
`Wᵛ W Wᵛ W`).

* `jHostChartL`: **the chart of the host letters on the pad, as a map of words** from the two probe letters to `W Wᵛ`,
  `χ` followed by the inclusion of the pad `S Sᵛ` into `W Wᵛ`;
* `jHostChartW`: the same chart on the wire twin of the two probes (the words `Wᵛ W Wᵛ W` of their realizations),
  read through the adjoints of the realizations; `jHostChartW_hom`, `jHostChartL_hom`: their readings.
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.UReal Notation.padIncl

/-- The word `Wᵛ W Wᵛ W` of the realization of a probe, in the letters `W`, `Wᵛ`. -/
abbrev jRealWord : Detectors.Alpha.AWords (LObjY) :=
  FreeMonoidalCategory.of (Sum.inl true) ⊗ (FreeMonoidalCategory.of (Sum.inl false) ⊗
    (FreeMonoidalCategory.of (Sum.inl true) ⊗ (FreeMonoidalCategory.of (Sum.inl false) ⊗ 𝟙_ _)))

/-- **The chart of the host letters on the pad as a map of words** from the two probe letters to `W Wᵛ`. -/
def jHostChartL :
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) :
      Detectors.Alpha.AWords (LObjY)) ⟶
    FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :=
  InducedCategory.homMk (InducedCategory.homMk (Y.jHostChart ≫ (padIncl)))

/-- **The chart of the host letters on the wire twin of the two probes**: the adjoints of the realizations of the two
probes in `Wᵛ W Wᵛ W`, the chart on the pad and the inclusion of the pad into `W Wᵛ`. -/
def jHostChartW : Y.jRealWord ⊗ Y.jRealWord ⟶
    FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :=
  InducedCategory.homMk (InducedCategory.homMk
    ((BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫ Y.jHostChart ≫
      (padIncl)))

/-- The probe host chart is the host chart followed by the pad inclusion. -/
theorem jHostChartL_hom : Y.jHostChartL.hom.hom = Y.jHostChart ≫ (padIncl) := rfl

/-- The wire host chart is the tensor of the adjoint real inclusions, then the host chart, then the
    pad inclusion. -/
theorem jHostChartW_hom : Y.jHostChartW.hom.hom =
    (BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ BimCat.adj ((UReal) false).toReal.incl.hom) ≫ Y.jHostChart ≫
      (padIncl) := rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
