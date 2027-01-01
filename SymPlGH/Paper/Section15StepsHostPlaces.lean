module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsCross
public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11, Lemma 15.51 ((10g)): every place survives in the host

For the passages `FPc` of the fine classes through the strings returning to a place `c`, the action of every place
`p_{c₁}` at the inner junction of the host `E_c = (V Vᵛ)^c` commutes with the passage of the fine classes of rows
(`HostPlacesRows`) and of columns (`HostPlacesCols`) through the host (15.hostplaces).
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

/-- **Every place survives in the host, rows** (Lemma 15.51, (15.hostplaces)): the action of every place `p_{c₁}` at
the inner junction of the host `(V Vᵛ)^c` commutes with the passage of the fine classes of rows through the host. -/
def HostPlacesRows (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  ∀ y : CodeFamily.Tup (shoreFamily M) sort → ℂ, IsPlace M sort y →
    (FPc [true, false]).cL * ((1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ) ⊗ₖ
        junctionAt (shoreKindCharts M) sort [true] [false] (T := [true, false]) rfl y) =
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := [true, false]) rfl y ⊗ₖ
        (1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ)) * (FPc [true, false]).cL

/-- **Every place survives in the host, columns** (Lemma 15.51, (15.hostplaces)): the action of every place
`p_{c₁}` at the inner junction of the host `(V Vᵛ)^c` commutes with the passage of the fine classes of columns
through the host. -/
def HostPlacesCols (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  ∀ y : CodeFamily.Tup (shoreFamily M) sort → ℂ, IsPlace M sort y →
    (FPc [true, false]).cR * ((1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ) ⊗ₖ
        junctionAt (shoreKindCharts M) sort [true] [false] (T := [true, false]) rfl y) =
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := [true, false]) rfl y ⊗ₖ
        (1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ)) * (FPc [true, false]).cR

end SymPlGH.Paper.Section15Steps
