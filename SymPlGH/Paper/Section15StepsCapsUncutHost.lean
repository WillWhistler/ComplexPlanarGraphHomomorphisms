module

public import SymPlGH.Paper.Section15StepsSingleLiftsStatements

/-!
# Section 15.11, Lemma 15.52 ((10h)): the caps of a leg, uncut, commute with the passages of the fine classes

For the passages `FPc` of the fine classes through the strings returning to a place `c`, and nonempty strings `S`,
`S'` of legs, the maps from `(S Vᵛ V S')^c` and from `(S V Vᵛ S')^c` to `(S S')^c` that apply the cap of the leg to the
two letters in the middle, with no cut between them, commute with the passages of the fine classes of rows
(`CapsUncutRows`) and of columns (`CapsUncutCols`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

/-- **The caps of a leg, uncut, rows** (Lemma 15.52): the cap of the leg on the two letters in the middle, with no cut
between them, commutes with the passages of the fine classes of rows. -/
def CapsUncutRows (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  ∀ (S S' : List Bool), S ≠ [] → S' ≠ [] → ∀ b : Bool,
    (FPc (S ++ S')).cL * ((1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ) ⊗ₖ uncutCapAt M sort pc S S' b) =
      (uncutCapAt M sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ)) *
        (FPc (S ++ ([b, !b] ++ S'))).cL

/-- **The caps of a leg, uncut, columns** (Lemma 15.52): the cap of the leg on the two letters in the middle, with no
cut between them, commutes with the passages of the fine classes of columns. -/
def CapsUncutCols (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  ∀ (S S' : List Bool), S ≠ [] → S' ≠ [] → ∀ b : Bool,
    (FPc (S ++ S')).cR * ((1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ) ⊗ₖ uncutCapAt M sort pc S S' b) =
      (uncutCapAt M sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ)) *
        (FPc (S ++ ([b, !b] ++ S'))).cR

end SymPlGH.Paper.Section15Steps
