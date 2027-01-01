module

public import SymPlGH.Paper.Section15DualLegRowsHost
public import SymPlGH.Paper.Section15DualLegSeed

/-!
# Lemma 15.39 for the dual leg: the seeds and the host of the passages at the charts `K′`

At the charts `K′ = dualLegCharts M` the seed of a string of legs is `w̃̄` on `Vᵛ` and `w̃` on `V`
(`Corner.stringSeedAtK'`), and the host of `K′` is the string `Vᵛ′ V′`, in the letters of the shore the string
`V Vᵛ` read as `Vᵛ V` of the dual leg, charted by the conjugate chart `G'_L` (`hostChartStrT`) with the passage `c'_Z`
of the host read through it (`hostZPassT`). This file states the seeds and the host of the passages of the fine
classes at `K′`, as Lemma 15.39 states them at the shore.

* `Corner.hostStrChartAtK'`, `Corner.hostCutChartAtK'`: the conjugate chart of the host at a place, and cut by the
  place on both sides;
* `Corner.finePassRowsK'`: the passage of the fine classes of rows of a wire of `K′`;
* `Corner.FinePassesSeedHostK'`: **the seeds and the host, both sides, at the charts `K′`**.

Paper: Lemma 15.39; Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

/-- **The conjugate chart of the host at a place**, in the coordinates of the string `Vᵛ′ V′ = V Vᵛ` of `K′` with
lists adjoined: `L_{p_c} ⊗ G'_L`. -/
def hostStrChartAtK' {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) :
    Matrix ((shoreFamily M).Tup sort × strType q [true, false]) ((shoreFamily M).Tup sort × (pair.rightSupport × Fin q)) ℂ :=
  listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStrT M

/-- **The conjugate chart of the host cut by the place on both sides**: `J′ = l(p_c) r(p_c) (L_{p_c} ⊗ G'_L)`, at
the charts `K′`. -/
def hostCutChartAtK' {N : ℕ} (sort : Fin N → Bool) (pc : (shoreFamily M).Tup sort → ℂ) :
    Matrix ((shoreFamily M).Tup sort × strType q [true, false]) ((shoreFamily M).Tup sort × (pair.rightSupport × Fin q)) ℂ :=
  returning (dualLegCharts M) sort pc [true, false] * hostStrChartAtK' M sort pc

/-- The passage of the fine classes of rows of a wire of `K′` that the fine classes pass, in the coordinates `S`. -/
def finePassRowsK' (d : FineCodeData M.X S.charts.right S.charts.left) {N : ℕ} (sort : Fin N → Bool)
    (pc : (shoreFamily M).Tup sort → ℂ) {T : List Bool}
    (W : FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.rightSupport)
      (pair.rightSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  W.cL

/-- **The seeds and the host, both sides, at the charts `K′`** (Lemma 15.39 for the dual leg): the passages of the
fine classes through the strings returning to the place have the seed `p_c ⊗ w̃̄ ⊗ ⋯` of `K′`, the fine classes pass
the lists by the inverse of the passages of the lists through them, and for the host `Vᵛ′ V′` of `K′` the conjugate
chart cut by the place maps onto the string returning to the place, the passage of the fine classes of rows through
it is the passage `c'_Z` of the host read through the conjugate chart, and the unit of the host is transparent. -/
def FinePassesSeedHostK' (d : FineCodeData M.X S.charts.right S.charts.left) {N : ℕ} (sort : Fin N → Bool)
    (pc : (shoreFamily M).Tup sort → ℂ)
    (FPc : ∀ T : List Bool, FinePasses (dualLegCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  (∀ T : List Bool, ((FPc T).seed : (shoreFamily M).Tup sort × strType q T → ℂ) =
      Corner.stringSeedAtK' M sort pc T) ∧
    (∀ T : List Bool, (FPc T).ρL = ((shoreFamily M).framePassage M.DL sort)ᴴ ∧
      (FPc T).ρR = ((shoreFamily M).framePassage M.DR sort)ᴴ) ∧
    hostCutChartAtK' M sort pc * (hostCutChartAtK' M sort pc)ᴴ = returning (dualLegCharts M) sort pc [true, false] ∧
    finePassRowsK' M d sort pc (FPc [true, false]) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostCutChartAtK' M sort pc) =
      (hostCutChartAtK' M sort pc ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        mixedListPass M sort (hostZPassT M) ∧
    Transparent (FPc [true, false]).cL (returning (dualLegCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) ∧
    Transparent (FPc [true, false]).cR (returning (dualLegCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0)

end Corner

end SymPlGH.Paper.Section15Steps
