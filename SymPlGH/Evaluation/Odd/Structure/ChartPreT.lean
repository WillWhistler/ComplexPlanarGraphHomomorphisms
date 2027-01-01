module

public import SymPlGH.Evaluation.Odd.Chains.PsiCorner
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport
public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppL
public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppR

/-!
# The chart data at the support pair with the mirror shore (Section 44)

Theorem 44.3 (the charts; the inclusions of `N`, `N'` and the change of realization are arrows of the natural
category; `z_c Y Yᵛ z_c` is the image under the chart of the product of the two matching fine corners, which are the
matching corners `e P` and `e Q` of the full chains of the two shores, Lemma 15.16).

At the inputs of Lemma 15.16 from the packages of the left shore on `W = F(V_(L,1))` and of the mirror shore read on
`W`
along a unitary carrying the seed (`BimCat.pairPreT`):

* `ShoreMatrices.chartPreT`: **the chart data in the opened category** — the algebra `N = F(A_L)` (`chartAlgebraL`),
  the algebra `N' = F(A_R)` (`chartAlgebraR`, from the charts of the sources, the fullness of the left positions and
  the centrality of the right positions in `N'`) and the maps `Ψ`;
* `ShoreMatrices.chartDataT`: **the chart data of the chain datum of the words** of these inputs, stated on
  `r195ToWords` itself, from the actuality of the projections, of the changes of realization and of `Ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pAL : CPass O.res V M.AL) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pAR : CPass O.res V M.AR)
  (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))
  (hjD : Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)))
  {seed : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ M.objW O hV hp pL1}
  {dim : DimData (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}
  {xR : cornerAlg hV} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : cornerAlg hV} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  {W' : BimCat (cornerRefFrobenius hV)} {seed' : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ W'}
  (SL : BimCat.ShorePackages xR hxR (M.objW O hV hp pL1) iR sR cL seed dim (M.leftPosS O hV) (M.rightPosS O hV))
  (QL : BimCat.ShoreSquares SL)
  (SR : BimCat.ShorePackages xL hxL W' iL sL cR seed' dim (M.rightPosS O hV) (M.leftPosS O hV))
  (QR : BimCat.ShoreSquares SR)
  (u : W' ⟶ M.objW O hV hp pL1) (hu : u ≫ BimCat.adj u = 𝟙 W') (hu' : BimCat.adj u ≫ u = 𝟙 (M.objW O hV hp pL1))
  (hseed : seed' ≫ u = seed)
  (zL_idem : ∀ i j, M.leftPosS O hV i ≫ M.leftPosS O hV j = if i = j then M.leftPosS O hV i else 0)
  (zR_idem : ∀ i j, M.rightPosS O hV i ≫ M.rightPosS O hV j = if i = j then M.rightPosS O hV i else 0)
  (zL_sum : ∑ i, M.leftPosS O hV i = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))))
  (zR_sum : ∑ j, M.rightPosS O hV j = 𝟙 (𝟙_ (BimCat (cornerRefFrobenius hV))))

/-- **The chart data in the opened category at the support pair with the mirror shore** (Section 44):
the algebra `N = F(A_L)` of the charts, the algebra `N' = F(A_R)` from the charts of the sources, the fullness of the
left positions and the centrality of the right positions in `N'`, and the maps `Ψ` into the products of the probes. -/
def chartPreT (full_r : M.LeftPosFull O hV hp pAR) (centR : M.RightPosCentral O hV hp pAR)
    (c₀ : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (Ψd : (BimCat.pairPreT SL QL SR QR u hu hu' hseed zL_idem zR_idem zL_sum zR_sum).PsiData c₀) :
    (BimCat.pairPreT SL QL SR QR u hu hu' hseed zL_idem zR_idem zL_sum zR_sum).ChartPre c₀ where
  A := M.chartAlgebraL O hV hp pAL pL1 pLv seed SL.hseed
  B := M.chartAlgebraR O hV hp pL1 pLv hjW hjD pAR seed SL.hseed full_r centR
  Ψ := Ψd.Ψ
  Ψ_supp := Ψd.Ψ_supp
  Ψ_coev := Ψd.Ψ_coev
  Ψ_iso := Ψd.Ψ_iso

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
