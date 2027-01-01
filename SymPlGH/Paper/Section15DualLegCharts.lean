module

public import SymPlGH.Paper.Section15StepsLiftsShores

/-!
# Lemma 15.17(a): the charts of the shore with the dual leg in the place of the leg

The second structure of piece labels `J′` is formed as `J` is, with the two letters in the other order. The charts
of Part D with the two legs exchanged (`KindCharts.swapLegs`) keep the coarse label wires and read the leg of the
letter `b` at the letter `!b`; the passage through the new dual leg is again the mate of the passage through the new
leg, the mate being an involution (`mate_mate`). At the matrices of the shores (`dualLegCharts`) the leg is
`Vᵛ = L_{-1}` and its dual is `V = L_1`, and the wire `Vᵛ V` of these charts is the wire `V Vᵛ` of the shore
(`dualLegCharts_strCarrier_pair`, `dualLegCharts_legString_pair`).

Paper: Lemma 15.17(a); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

/-- **The mate is an involution**: `mate (mate f) = f`. -/
theorem mate_mate {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (f : Matrix (X × A) (A × X) ℂ) : SymPlGH.Paper.StepsDualYB.mate (SymPlGH.Paper.StepsDualYB.mate f) = f := by
  ext p q
  simp [SymPlGH.Paper.StepsDualYB.mate, Matrix.conjTranspose_apply]

section Swap

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}

/-- The passage through the leg is the mate of the passage through the dual leg. -/
theorem KindCharts.legMate_symm (K : KindCharts R F q) (s : Bool) :
    (K.legCarrier true).pass s = SymPlGH.Paper.StepsDualYB.mate ((K.legCarrier false).pass s) := by
  rw [K.legMate s, mate_mate]

/-- **The charts with the two legs exchanged**: the coarse label wires as in `K`, and the leg of the letter `b`
read at the letter `!b`, its side, degree, chart and passages included. -/
def KindCharts.swapLegs (K : KindCharts R F q) : KindCharts R F q where
  kindSide := K.kindSide
  kindCurrent := K.kindCurrent
  kindChart := K.kindChart
  kindIso := K.kindIso
  legSide b := K.legSide (!b)
  legCurrent b := K.legCurrent (!b)
  legChart b := K.legChart (!b)
  legIso b := K.legIso (!b)
  legCarrier b := K.legCarrier (!b)
  legMate s := K.legMate_symm s

variable (K : KindCharts R F q)

@[simp] theorem KindCharts.swapLegs_legCarrier (b : Bool) : K.swapLegs.legCarrier b = K.legCarrier (!b) := rfl

@[simp] theorem KindCharts.swapLegs_legWord (b : Bool) : K.swapLegs.legWord b = K.legWord (!b) := rfl

/-- Exchanging the legs twice gives the charts back. -/
theorem KindCharts.swapLegs_swapLegs : K.swapLegs.swapLegs = K := by
  cases K
  simp only [KindCharts.swapLegs, Bool.not_not]

/-- The list wire is unchanged by the exchange of the legs. -/
theorem KindCharts.swapLegs_listChart {N : ℕ} (sort : Fin N → Bool) :
    K.swapLegs.listChart sort = K.listChart sort := rfl

/-- **A leg of the exchanged charts is the other leg of `K`**, for the passages of the coarse label wires. -/
theorem KindCharts.swapLegs_strCarrier_single (b : Bool) :
    K.swapLegs.strCarrier [b] = K.strCarrier [!b] := rfl

/-- **The string `Vᵛ V` of the exchanged charts is the string `V Vᵛ` of `K`**, for the passages of the coarse label
wires. -/
theorem KindCharts.swapLegs_strCarrier_pair (b : Bool) :
    K.swapLegs.strCarrier [b, !b] = K.strCarrier [!b, b] := by
  cases b <;> rfl

/-- **The string `Vᵛ V` of the exchanged charts, as a wire, is the string `V Vᵛ` of `K`.** -/
theorem KindCharts.swapLegs_legString_pair (b : Bool) :
    K.swapLegs.legString [b, !b] = K.legString [!b, b] := by
  cases b <;> rfl

end Swap

section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The charts of the shore with the dual leg in the place of the leg** (Lemma 15.17(a), `J′`): the leg is
`Vᵛ = L_{-1}`, of degree `-1`, and its dual is `V = L_1`. -/
def dualLegCharts (M : pair.ShoreMatrices C finite charts) :
    KindCharts (FramedCyclicPresentation.localPalette D period) (outerCodeFamily _ _ M.hL M.hR) q :=
  (shoreKindCharts M).swapLegs

variable (M : pair.ShoreMatrices C finite charts)

/-- The leg of the exchanged charts is `Vᵛ`. -/
theorem dualLegCharts_legCarrier_true : (dualLegCharts M).legCarrier true = M.Lv := rfl

/-- The dual leg of the exchanged charts is `V`. -/
theorem dualLegCharts_legCarrier_false : (dualLegCharts M).legCarrier false = M.L1 := rfl

/-- The wires of the coarse labels of the exchanged charts are those of the shore. -/
theorem dualLegCharts_listChart {N : ℕ} (sort : Fin N → Bool) :
    (dualLegCharts M).listChart sort = (shoreKindCharts M).listChart sort := rfl

/-- **The wire `Vᵛ V` of the exchanged charts is the wire `V Vᵛ` of the shore**, for the passages of the coarse
label wires. -/
theorem dualLegCharts_strCarrier_pair :
    (dualLegCharts M).strCarrier [false, true] = (shoreKindCharts M).strCarrier [true, false] := rfl

/-- The leg `Vᵛ` of the exchanged charts is the dual leg of the shore, and its dual `V` the leg. -/
theorem dualLegCharts_strCarrier_single (b : Bool) :
    (dualLegCharts M).strCarrier [b] = (shoreKindCharts M).strCarrier [!b] := rfl

/-- **The wire `Vᵛ V` of the exchanged charts, as a wire, is the wire `V Vᵛ` of the shore.** -/
theorem dualLegCharts_legString_pair :
    (dualLegCharts M).legString [false, true] = (shoreKindCharts M).legString [true, false] := rfl

end Shore

end SymPlGH.Paper.Section15Steps
