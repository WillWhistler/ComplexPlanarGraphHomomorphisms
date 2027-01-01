module

public import SymPlGH.Evaluation.Odd.Structure.ShorePiOf
public import SymPlGH.Evaluation.Odd.Structure.ShoreOppFixed
public import SymPlGH.Evaluation.Odd.Structure.ShorePairData

/-!
# The packages and the squares of the left shore at a support pair (Lemma 15.17)

Lemma 15.17, at the left shore of a support pair, on a joint opening,
at a component passing `V`, `Vᵛ`, `D_L`, `A_R`, `A_L`, and at the right position `p = z^R_j` of a right slot:

* `ShorePair.shorePkgsL`: **the packages of the left shore** of the two shores of a support pair over a code family,
  with the commutation of the S-host with the projection onto `A` (`ShoreSide.Corner.shore_hcpi` at the corner data of
  the left shore), the own positions `z^L_l` and the opposite positions `z^R_r` of the slots;
* `ShorePair.shoreSquaresL`: **the squares of the left shore**, with the left square of the compressed action
  (`ShoreSide.Corner.hΓ_holds`) and the fixed curries of the right positions (`ShoreSide.shore_oppFixed` at the readers
  of the left shore);
* `ShoreMatrices.shorePkgsL`, `ShoreMatrices.shoreSquaresL`: the same at the matrices `M : ShoreMatrices` of the left
  shore, on a joint old opening (`shore_hcpi`, `hΓ_holds`, `shore_oppFixed`).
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
  (pD : CPass O.res V P.L.D) (pA : CPass O.res V P.L.A) (pW : CPass O.res V P.L.W)
  (pWv : CPass O.res V P.L.Wv) (pN : CPass O.res V P.L.N)

/-- **The packages of the left shore** (Lemma 15.17) at the right position `p` of a right
slot, with the own positions `z^L_l` and the opposite positions `z^R_r`. -/
abbrev shorePkgsL (hi : O.sort i = e true) :=
  P.L.shorePkgs O hV hp i pD pA pW pWv pN hi (P.leftCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)

/-- **The squares of the left shore** (Lemma 15.17) at the right position `p` of a right
slot. -/
def shoreSquaresL (hi : O.sort i = e true) :
    BimCat.ShoreSquares (P.shorePkgsL O hV hp i pD pA pW pWv pN hi) :=
  P.L.shoreSquares O hV hp i pD pA pW pWv pN hi (P.leftCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)
    (P.leftCorner.hΓ_holds O hV hp i pD pA pW pWv pN hi (P.leftCorner.shore_hcpi O hV hp i pD pA pW pWv pN hi)
      (P.L.shore_oppFixed O hV hp i pD pA pW pWv P.leftOpp hi))
    (P.L.shore_oppFixed O hV hp i pD pA pW pWv P.leftOpp hi)

end ShorePair

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL)

/-- **The packages of the left shore** (Lemma 15.17) at the right position `p` of a right
slot, with the own positions `z^L_l`, `l < h_L`, and the opposite positions `z^R_r`, `r < h_R`. -/
abbrev shorePkgsL (hi : O.sort i = true) :=
  M.shorePkgs O hV hp i pDL pAR pL1 pLv pAL hi (M.shore_hcpi O hV hp i pDL pAR pL1 pLv pAL hi)

/-- **The squares of the left shore** (Lemma 15.17) at the right position `p` of a right
slot. -/
def shoreSquaresL (hi : O.sort i = true) :
    BimCat.ShoreSquares (M.shorePkgsL O hV hp i pDL pAR pL1 pLv pAL hi) :=
  M.shoreSquares' O hV hp i pDL pAR pL1 pLv pAL hi (M.shore_hcpi O hV hp i pDL pAR pL1 pLv pAL hi)
    (M.shore_oppFixed O hV hp i pDL pAR pL1 pLv hi)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
