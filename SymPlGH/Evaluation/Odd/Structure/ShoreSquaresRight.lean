module

public import SymPlGH.Evaluation.Odd.Structure.ShoreRightCorner
public import SymPlGH.Evaluation.Odd.Structure.ShorePairData

/-!
# The packages and the squares of the mirror shore at a support pair (Lemma 15.17)

Lemma 15.17 at the other shore, on a joint opening, at a
component passing `V_(R,-1)`, `V_(R,1)`, `D_R`, `A_L`, `A_R`, and at the left position `p = z^L_l` of a left slot:

* `ShorePair.shorePkgsR`: **the packages of the mirror shore** of the two shores of a support pair over a code family
  (the side `P.R` with its readers `P.rightOpp` and its corner data `P.rightCorner`), with the commutation of the
  S-host with the projection onto `A`, the positions `z^R_r` of the right slots as own positions and those `z^L_l` of
  the left slots as opposite positions;
* `ShorePair.shoreSquaresR`: **the squares of the mirror shore**, with the left square of the compressed action and
  the fixed curries of the left positions;
* `ShoreMatrices.shorePkgsR`, `ShoreMatrices.shoreSquaresR`: the same at the matrices `M : ShoreMatrices`, the
  instance `M.rightSide` with the readers `M.rightOpp` and the corner data `M.rightCorner` (`shore_hcpiR`, `hΓ_holdsR`,
  `shore_oppFixedR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace ShorePair

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (P : ShorePair F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V P.R.D) (pA : CPass O.res V P.R.A) (pW : CPass O.res V P.R.W)
  (pWv : CPass O.res V P.R.Wv) (pN : CPass O.res V P.R.N)

/-- **The packages of the mirror shore** (Lemma 15.17 at the mirror shore) at the left position `p` of
a left slot, with the positions `z^R_r` as own positions and `z^L_l` as opposite positions. -/
abbrev shorePkgsR (hi : O.sort i = e false) :=
  P.R.shorePkgs O hV hp i pD pA pW pWv pN hi (P.rightCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)

/-- **The squares of the mirror shore** (Lemma 15.17 at the mirror shore) at the left position `p`
of a left slot. -/
def shoreSquaresR (hi : O.sort i = e false) :
    BimCat.ShoreSquares (P.shorePkgsR O hV hp i pD pA pW pWv pN hi) :=
  P.R.shoreSquares O hV hp i pD pA pW pWv pN hi (P.rightCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)
    (P.rightCorner.hΓ_holds O hV hp i pD pA pW pWv pN hi (P.rightCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)
      (P.R.shore_oppFixed O hV hp i pD pA pW pWv P.rightOpp hi))
    (P.R.shore_oppFixed O hV hp i pD pA pW pWv P.rightOpp hi)

end ShorePair

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR)

/-- **The packages of the mirror shore** (Lemma 15.17 at the mirror shore) at the left position `p` of
a left slot, with the positions `z^R_r`, `r < h_R`, as own positions and `z^L_l`, `l < h_L`, as opposite positions. -/
abbrev shorePkgsR (hi : O.sort i = false) :
    BimCat.ShorePackages (M.rightSide.pos O hV i) (M.rightSide.pos_central O hV i)
      (carrierData O.res M.R1 hV hp pR1).letter (M.rightSide.pos_idem O hV i) (M.rightSide.pos_star O hV i)
      (chartUnitScale (Fin q) pair.leftSupport) (M.shoreSeedR O hV hp pR1) BimCat.bimDimData (M.rightPosS O hV)
      (M.leftPosS O hV) :=
  M.rightSide.shorePkgs O hV hp i pDR pAL pR1 pRv pAR hi (M.shore_hcpiR O hV hp i pDR pAL pR1 pRv pAR hi)

/-- **The squares of the mirror shore** (Lemma 15.17 at the mirror shore) at the left position `p`
of a left slot. -/
def shoreSquaresR (hi : O.sort i = false) :
    BimCat.ShoreSquares (M.shorePkgsR O hV hp i pDR pAL pR1 pRv pAR hi) :=
  M.rightSide.shoreSquares O hV hp i pDR pAL pR1 pRv pAR hi (M.shore_hcpiR O hV hp i pDR pAL pR1 pRv pAR hi)
    (M.hΓ_holdsR O hV hp i pDR pAL pR1 pRv pAR hi (M.shore_hcpiR O hV hp i pDR pAL pR1 pRv pAR hi)
      (M.shore_oppFixedR O hV hp i pDR pAL pR1 pRv hi))
    (M.shore_oppFixedR O hV hp i pDR pAL pR1 pRv hi)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
