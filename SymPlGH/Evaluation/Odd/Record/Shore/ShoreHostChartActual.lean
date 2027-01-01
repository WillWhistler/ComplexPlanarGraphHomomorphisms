module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits

/-!
# The host chart of the probe of a side is a supported actual map (Section 15)

See Section 15.

* `ShoreSideInputs.hostChart_actual`: **the left action of the corner probe in the S-host chart, carried into `Y Yᵛ`
  along an identification `v` of the wire with `Y`, is a supported actual map**, under the hypotheses of
  `ShoreSideInputs.sideRealize_actual`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {σ : M.Side}
  {O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg} {i : Fin (O.n + 2)}
  {pD : CPass O.res V σ.D} {pA : CPass O.res V σ.A} {pW : CPass O.res V σ.W}
  {pWv : CPass O.res V σ.Wv} {pN : CPass O.res V σ.N}
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))}
  {hi : O.sort i = σ.s} (G : ShoreSideInputs σ O hV hp i pD pA pW pWv pN act₀ hi)

/-- **The host chart of the probe of a side is a supported actual map** (Section 15): the left action of the
corner probe in the S-host chart, carried into `Y Yᵛ` by the cut wire along `v` and its conjugate. -/
theorem ShoreSideInputs.hostChart_actual (hcpi : σ.HcPi O hV hp i pD pA pW pWv pN hi)
    {Y : BimCat (cornerRefFrobenius hV)} (v : (carrierData O.res σ.W hV hp pW).letter ⟶ Y)
    {rY : ReadWords.RangeLetterData act₀ Y} {rYd : ReadWords.RangeLetterData act₀ (BimCat.dualObj Y)}
    (rv : RangeActual act₀ G.rW rY v)
    (rcj : RangeActual act₀ G.rangeMd rYd (BimCat.conjHom (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v)))
    (ruA : RangeActual act₀ (rangeUnit act₀) G.rA (σ.unitAR O hV hp pA))
    (hsc : ScalarClosed act₀ (hadamardClassScale (Fin q))) :
    RangeActual act₀ G.rangeD (rangeTensor act₀ rY rYd)
      ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi).actChart (σ.hostZeta O hV hp pD pA) (σ.unitB O hV hp pA) ≫
        (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v ⊗ₘ
          BimCat.conjHom (σ.carryCut O hV hp i pD pA pW pWv pN hi hcpi v))) :=
  (G.j_d.comp ((RangeActual.rightUnitor_inv G.rD).comp (((ruA.smul hsc).whiskerLeft G.rD).comp
    (G.host_hom.comp G.hostMap.adjoint)))).comp ((G.jM.comp rv).tensor rcj)

end SymPlGH.Evaluation.Odd.Record
