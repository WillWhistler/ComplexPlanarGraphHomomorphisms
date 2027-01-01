module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellVacua
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.ChainActual

@[expose] public section

attribute [local simp] Function.swap

/-!
# The piece over the fused letter at the cell (Lemma 15.17)

Lemma 15.17 (the `C`-actions act on `W^v e` and `eW` in the middle; the pair `V V^v` cut in
the middle; the vacuum of the cut; the piece over `b`,
nested as `Sᵛ (S Sᵛ) S` with the bundle of `J` in the middle).

At the cell `c₀ = (l₀, r₀)`:

* `cellChartχ_cut2`, `cellVacιChart_cut2`: the corner chart passes the two-sided cut by the position `z_{c₀}` of the
  cell, so the realization of the cut host vacuum in a pair word is fixed by that cut;
* `cellJProj b`: **the projection onto the cut host vacuum in the pair word** `W Wᵛ` (`b = false`) or `Wᵛ W`
  (`b = true`), idempotent, self-adjoint and fixed on both sides by the left action of `z_{c₀}`;
* `leftMidProj`: the projection `Π_J` of the left shore read on the base word `[V, Vᵛ]` of the middle pair through the
  range letters `W = F(V)` and `Wᵛ ≅ F(Vᵛ)`, actual over the members opened by the slots before the last two;
* `leftPiece`: **the piece over the fused letter of the left shore** on the word `[Vᵛ, V, Vᵛ, V]` of the pair and its
  dual pair: the projection of the middle pair in the nest `Vᵛ ((V Vᵛ) V)` (`pieceNest`), actual, idempotent,
  self-adjoint and cut on both sides by `z_{c₀}` after its first letter (Lemma 15.17).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural lact_comp)
open scoped Kronecker

section Generic

universe u v

variable {Cc : Type u} [Category.{v} Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc]
  [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc]

end Generic

section Bases

universe u₄ v₄

end Bases

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
    (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))

section Cell

end Cell

section Left

end Left

section Source

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

end Source

section Right

end Right

end SymPlGH.Evaluation.Odd.Record
