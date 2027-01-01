module

public import SymPlGH.Paper.Section15Footnotes

/-!
# Section 15.11: every list of numbers of both kinds has a place

A list of numbers with a number `𝔩` of the classes of rows and a number `𝔯` of the classes of columns has the place
`c = (𝔩, 𝔯)` of the distinguished classes; so the statements of Section 15 made at every place of such a list
(Lemmas 15.43, 15.46 and 15.47 among them) are made at actual places.

* `isPlace_exists`: the place `p_c` exists at every list of numbers of both kinds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Every list of numbers of both kinds has a place**: for a number `𝔩` of the classes of rows and a number `𝔯` of
the classes of columns, the place projection `p_c` of the distinguished classes at `c = (𝔩, 𝔯)` is a place. -/
theorem isPlace_exists {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
    (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) {l r : Fin N}
    (hl : sort l = false) (hr : sort r = true) :
    ∃ pc : CodeFamily.Tup (shoreFamily M) sort → ℂ, IsPlace M sort pc :=
  ⟨_, l, r, hl, hr, cast (congrArg (shoreFamily M).X hl.symm) charts.left.referenceClass,
    cast (congrArg (shoreFamily M).X hr.symm) charts.right.referenceClass, cast_heq _ _, cast_heq _ _, rfl⟩

end SymPlGH.Paper.Section15Steps
