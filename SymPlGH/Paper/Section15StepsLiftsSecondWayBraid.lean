module

public import SymPlGH.Paper.Section15StepsLiftsSecondWay
public import SymPlGH.Paper.Section15StepsStringPassagesProofBraid

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way satisfies the Yang–Baxter relation

The passages `c^Z_{D_L}` and `c^Z_{D_R}` of the second way, realised in the padded string `T_Y⁺`, satisfy the
Yang–Baxter relation with the passage of the fine classes of rows through those of columns of Step 1, by
Lemma 13.5 (the five-wire lemma) with the common transparent vector `ρ_Y⁺ 𝔱` in the range of `Q_Z`.

* `secondPass_braid`: the half-braid of the passage of Step 1 and the two passages of the second way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {d : FineCodeData M.X charts.right charts.left} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

include xfer conj keep in
/-- **Lemma 15.48 ((10d)), the second way satisfies the Yang–Baxter relation** (Lemma 13.5): the passages
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)` of the fine classes of rows and of columns through the range of `Q_Z`,
realisable, passages on that range, with a common nonzero transparent vector `v = Q_Z v`, satisfy the half-braid
relation with the passage of the fine classes of rows through those of columns. -/
theorem secondPass_braid (Y : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (PL : LiftedString (FP := FP) [(false, false)])
    (ρPL : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) PL.Λ.L ℂ) (νPL : ℝ)
    (PR : LiftedString (FP := FP) [(true, false)])
    (ρPR : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) PR.Λ.L ℂ) (νPR : ℝ)
    (hQ : (shoreKindCharts M).Realisable sort (padded (realPow n)) (padded (realPow n))
      (zRange M sort pc Y.Λ.bim (realPow n) ρ ν))
    (Qh : (zRange M sort pc Y.Λ.bim (realPow n) ρ ν)ᴴ = zRange M sort pc Y.Λ.bim (realPow n) ρ ν)
    (Qi : zRange M sort pc Y.Λ.bim (realPow n) ρ ν * zRange M sort pc Y.Λ.bim (realPow n) ρ ν =
      zRange M sort pc Y.Λ.bim (realPow n) ρ ν)
    (hL : PassageOnRange (zRange M sort pc Y.Λ.bim (realPow n) ρ ν) (secondPass Y n ρ ν false PL ρPL νPL))
    (hR : PassageOnRange (zRange M sort pc Y.Λ.bim (realPow n) ρ ν) (secondPass Y n ρ ν true PR ρPR νPR))
    (realL : ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor
        (shoreFineWires M d).wordL).Realisable
      ((shoreFineWires M d).wordL.tensor
        (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))))
      (secondPass Y n ρ ν false PL ρPL νPL)ᴴ)
    (realR : ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))).tensor
        (shoreFineWires M d).wordR).Realisable
      ((shoreFineWires M d).wordR.tensor
        (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n)))))
      (secondPass Y n ρ ν true PR ρPR νPR)ᴴ)
    (v : CodeFamily.Tup (shoreFamily M) sort × strType q (padded (realPow n)) → ℂ)
    (hv : zRange M sort pc Y.Λ.bim (realPow n) ρ ν *ᵥ v = v) (hv0 : v ≠ 0)
    (tL : Transparent (secondPass Y n ρ ν false PL ρPL νPL) v)
    (tR : Transparent (secondPass Y n ρ ν true PR ρPR νPR) v) :
    ProbeHalfBraid (shoreFineWires M d).cross (secondPass Y n ρ ν false PL ρPL νPL)
      (secondPass Y n ρ ν true PR ρPR νPR) :=
  finePasses_braid M xfer conj keep d
    (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded (realPow n))))
    hQ Qh Qi hL hR realL realR v hv hv0 tL tR

end SymPlGH.Paper.Section15Steps
