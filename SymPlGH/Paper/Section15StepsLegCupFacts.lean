module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsStringPassages
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal

/-!
# Section 15.11: the cups of a leg and the seeds at the shores (statements)

The facts on the legs that the cups of Lemma 15.45 use, at the matrices of the shores:

* `capRealisable_statement`: the caps of `Vᵛ V` and of `V Vᵛ` are realisable;
* `capActs_statement`: they commute with the two actions of the list algebra (the coarse classes pass
  the cups of a leg, Lemma 15.31, second remark);
* `seedCoarse_statement`: the seed `w̃ ⊗ ⋯` of every string of legs is transparent for the coarse label
  wires: `(ξ ⊗ w̃_T) · η = ξ η ⊗ w̃_T` (Lemmas 15.32 and 15.39).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The caps of a leg are realisable**, at matrices of the shores with the exact transfer of their bank
to the local palette (`FineToLocal`), for a field with a conjugation. -/
def capRealisable_statement (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) : Prop :=
  ∀ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder)
    (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder),
    SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr → 0 < q → 0 < period →
    ∀ (conj : D.presentation.field.K →+* D.presentation.field.K),
      (∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) →
      (shoreKindCharts M).Realisable sort [false, true] [] (cap M sort) ∧
        (shoreKindCharts M).Realisable sort [true, false] [] (cap' M sort)

/-- **The caps of a leg commute with the two actions of the list algebra.** -/
def capActs_statement (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) : Prop :=
  ActsCommute M sort [false, true] [] (cap M sort) ∧ ActsCommute M sort [true, false] [] (cap' M sort)

/-- **The seeds of the strings of legs are transparent for the coarse label wires**: the right action of
`η` on `ξ ⊗ w̃_T` is `ξ η ⊗ w̃_T`. -/
def seedCoarse_statement (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) : Prop :=
  ∀ (T : List Bool) (ξ η : CodeFamily.Tup (shoreFamily M) sort → ℂ),
    adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η *ᵥ
        (fun z => ξ z.1 * Corner.strSeed M T z.2) =
      fun z => (shoreFamily M).frameProd sort ξ η z.1 * Corner.strSeed M T z.2

end SymPlGH.Paper.Section15Steps
