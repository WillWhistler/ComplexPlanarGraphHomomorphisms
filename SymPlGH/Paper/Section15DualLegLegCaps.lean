module

public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15DualLegCharts

/-!
# Lemma 15.17(a), the dual leg: the caps of a leg commute with the two actions of the list algebra

At the charts `K′ = dualLegCharts M` the string `Vᵛ V` of the letters `[false, true]` is the string `V Vᵛ` of the
shore and conversely, so the caps of `K′` are the caps of the shore in the other order: they are natural maps of
carriers onto the unit, and commute with the two actions of the list algebra.

* `legCap_homK'`, `legCap'_homK'`: the caps of `Vᵛ V` and of `V Vᵛ` of `K′` are natural;
* `capActs_statementK'`, `capActsK'`: the caps of `K′` commute with the two actions.

Paper: Lemma 15.17(a); Lemma 15.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The cap of `Vᵛ V` of `K′` is natural**: it is the cap of `V Vᵛ` of the shore. -/
theorem legCap_homK' (M : pair.ShoreMatrices C finite charts) :
    Carrier.Hom ((dualLegCharts M).strCarrier [false, true]) ((dualLegCharts M).strCarrier []) (legCapVec q) :=
  legCap'_hom M

/-- **The cap of `V Vᵛ` of `K′` is natural**: it is the cap of `Vᵛ V` of the shore. -/
theorem legCap'_homK' (M : pair.ShoreMatrices C finite charts) :
    Carrier.Hom ((dualLegCharts M).strCarrier [true, false]) ((dualLegCharts M).strCarrier []) (legCapVec q) :=
  legCap_hom M

/-- **The caps of a leg of `K′` commute with the two actions of the list algebra.** -/
def capActs_statementK' (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) : Prop :=
  ActsCommuteGen M (dualLegCharts M) sort [false, true] [] (cap M sort) ∧
    ActsCommuteGen M (dualLegCharts M) sort [true, false] [] (cap' M sort)

/-- **The caps of a leg of `K′` commute with the two actions of the list algebra** (the coarse classes pass the
cups of a leg, Lemma 15.32, second remark). -/
theorem capActsK' (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    capActs_statementK' M sort := by
  refine ⟨fun η => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩
  · rw [cap_eq]; exact adjLeft_kron_comm sort _ η
  · rw [cap_eq]; exact adjRight_carrierHom sort _ _ _ (legCap_homK' M) η
  · rw [cap'_eq]; exact adjLeft_kron_comm sort _ η
  · rw [cap'_eq]; exact adjRight_carrierHom sort _ _ _ (legCap'_homK' M) η

end SymPlGH.Paper.Section15Steps
