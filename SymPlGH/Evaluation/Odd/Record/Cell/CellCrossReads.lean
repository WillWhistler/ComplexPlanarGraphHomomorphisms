module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDescent
public import SymPlGH.Evaluation.Odd.Fine.PresentCutMix
public import SymPlGH.Evaluation.Odd.Fine.PairCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The joint crossing at the cell, read by the padded presentations of the matching cut (Section 15)

Lemma 15.17 (the lifted maps at the matching cut, read through the pads `S = eW` and
`Sᵛ = Wᵛe`), Lemma 15.16 (the free presentations of the cut probes, letter by letter,
read a carrier map of a word of two letters as its matrix), Lemma 15.16 (the joint crossing `C` with
`e`-corner `e F(τ)`), Lemma 15.16 (the mixed exchange `τ` of the fine family).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`:

* `cellTwist_carrier`: the compression of the opened mixed exchange `F(τ)` by the corner isometries `k` of the two
  shores, followed by the corner isometries and the comparison `F(D_R) ⊗ F(D_L) ≅ F(D_R ⊗ D_L)`, is the corner
  isometries and the comparison `F(D_L) ⊗ F(D_R) ≅ F(D_L ⊗ D_R)` followed by the opening of `τ`;
* `cellCross_readsCut`: **the presentations of the cuts of the two probes read the compressed `F(τ)` as `τ`**;
* `cellCross_readsPair`: **the padded presentations of the two probes at the matching cut read the joint crossing
  `C : P Q → Q P` as the mixed exchange `τ`**; `cellCross_readsPair_fine`: the same with `τ` the mixed exchange of a
  fine family (Lemma 15.16: both are the conjugate of the double fine compression of the four-cycle of the core).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.PJ Notation.Pre Notation.actc Notation.rlc RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR RNatCell.Notation.SDc
  RNatCell.Notation.IM RNatCell.Notation.IH Notation.LetM Notation.LetH Notation.CrossE RNatCell.Notation.adjB_kL_etc

set_option hygiene false in
local notation "pLR" => passesCarrier_tensor O.res hV hp _ _ pDL pDR

set_option hygiene false in
local notation "pRL" => passesCarrier_tensor O.res hV hp _ _ pDR pDL

/-- **The compressed opened mixed exchange is the opening of `τ` on the corners** (Lemmas 13.19 and 15.16): followed by
the corner isometries and the comparison `F(D_R) ⊗ F(D_L) ≅ F(D_R ⊗ D_L)`, the compression of `F(τ)` by the corner
isometries is the corner isometries and the comparison `F(D_L) ⊗ F(D_R) ≅ F(D_L ⊗ D_R)` followed by the opening of
`τ`. -/
theorem cellTwist_carrier :
    ((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ≫ (kR ⊗ₘ kL) ≫
        (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (pRL)).hom =
      (kL ⊗ₘ kR) ≫ (carrierTensorIso O.res M.DL M.DR hV hp pDL pDR (pLR)).hom ≫
        carrierHom O.res hV hp M.mixed_hom (pLR) (pRL) := by
  have e : TwS ≫ (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (pRL)).hom =
      (carrierTensorIso O.res M.DL M.DR hV hp pDL pDR (pLR)).hom ≫ carrierHom O.res hV hp M.mixed_hom (pLR) (pRL) := by
    simp only [OddSupportPair.ShoreMatrices.shoreTwist, tensorOpened, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (pRL)).hom)
      (cellTwist_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)).trans
      ((Category.assoc _ _ _).trans (congrArg ((kL ⊗ₘ kR) ≫ ·) e)))

/-- **The presentations of the cuts of the two probes read the compressed opened mixed exchange as `τ`** (Lemma 15.16:
the free presentations of the cuts, letter by letter, read a carrier map of the word of the two letters as its
matrix; Lemma 15.17). -/
theorem cellCross_readsCut :
    ReadsCutMix O.res hV hp M.DL M.DR pDL pDR kL kR ((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL))
      (M.family.exchange false true).exchange :=
  readsCutMix_of_carrier O.res hV hp M.DL M.DR pDL pDR (pLR) kL kR (pRL) M.mixed_hom
    (cellTwist_carrier M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)

/-- The two-letter left padding changes carry the joint crossing to the compressed opened mixed exchange, in the form
of the padded presentations of two letters. -/
theorem cellCross_padLeftMix (W H : BimCat (cornerRefFrobenius hV)) :
    ((ReadWords.projRead (LetM) ◁ ((CrossE).hom ▷ W)) ▷ H) ≫
        padLeftMapMix BimCat.bimMonoidalDagger
          (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
          (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false)) W H =
      padLeftMapMix BimCat.bimMonoidalDagger
          (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
          (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true)) W H ≫
        (α_ (SDc false).X.DF.obj (SDc true).X.DF.obj ((ReadWords.projRead (LetM) ⊗ W) ⊗ H)).inv ≫
        (((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ▷ ((ReadWords.projRead (LetM) ⊗ W) ⊗ H)) ≫
        (α_ (SDc true).X.DF.obj (SDc false).X.DF.obj ((ReadWords.projRead (LetM) ⊗ W) ⊗ H)).hom :=
  cellCross_padLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz W H

/-- **The padded presentations of the two probes at the matching cut read the joint crossing as the mixed exchange**
(Lemmas 15.16 and 15.17): the presentations of `P Q` and of `Q P` with the pads `S = eW` and
`Sᵛ = Wᵛe` read the joint crossing `C : P Q → Q P` as `τ`. -/
theorem cellCross_readsPair :
    PaddingPresentations.ReadsL₂ (PaddingPresentations.tensor (PJ false) (PJ true))
      (PaddingPresentations.tensor (PJ true) (PJ false)) (InducedCategory.homMk (CrossE).hom)
      (Coord.ofMat (X := ⟨_⟩ ⊗ ⟨_⟩) (Y := ⟨_⟩ ⊗ ⟨_⟩) (M.family.exchange false true).exchange) :=
  wordPadding_mix_readsL (D₁ := (SDc false).X.DF.obj) (D₂ := (SDc true).X.DF.obj) (z₁ := (hostc).p)
    (z₂ := (hostR).p) (read := ReadWords.extRead (actc) (Pre).toShores.read) (m := Sum.inr (LetM))
    (h := Sum.inr (LetH)) (x₁ := Sum.inl (.P false)) (x₂ := Sum.inl (.P true))
    (φ := (CrossE).hom) (g := (kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL))
    (T := (M.family.exchange false true).exchange) O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base)
    (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D false)).base) ((passc) (rlc (.D true)).base)
    (hostc).k (hostR).k
    (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
    (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (Detectors.restrictMate BimCat.bimMonoidalDagger (evMate (SDc false).X.chiL) (IH false))
    (Detectors.restrictMate_unitary (d := BimCat.bimMonoidalDagger) _
      (evMate_chi_unitary (SDc false).X (hsdc) (SDc false).he)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (ReadWords.Shores.extPadJoint_commR (R := O.res) (hV := hV) (act₀ := actc) (h' := Sum.inr (LetH))
        (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false)
        (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          false)))
    (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
    (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (Detectors.restrictMate BimCat.bimMonoidalDagger (evMate (SDc true).X.chiL) (IH true))
    (Detectors.restrictMate_unitary (d := BimCat.bimMonoidalDagger) _
      (evMate_chi_unitary (SDc true).X (hsdR) (SDc true).he)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (ReadWords.Shores.extPadJoint_commR (R := O.res) (hV := hV) (act₀ := actc) (h' := Sum.inr (LetH))
        (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true)
        (cellPadIH_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          true)))
    (hostc).kiso (hostc).krange (hostc).hpA (hostR).kiso (hostR).krange (hostR).hpA
    (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (SDc false).M_supp)
    (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (unitRight_Md (hsdc) (SDc false).M_supp))
    (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
      (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (SDc true).M_supp)
    (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
      (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (unitRight_Md (hsdR) (SDc true).M_supp))
    (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ e)
    (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ e)
    (cellCross_readsCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
    (fun W => cellCross_padLeftMix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw hVe hpe hVz W _)

/-- **The joint crossing is read as the mixed exchange of the fine family** (Lemma 15.16: the mixed exchanges of the
matrices of the shores and of the fine family are the conjugate of the double fine compression of the four-cycle of the
core). -/
theorem cellCross_readsPair_fine :
    PaddingPresentations.ReadsL₂ (PaddingPresentations.tensor (PJ false) (PJ true))
      (PaddingPresentations.tensor (PJ true) (PJ false)) (InducedCategory.homMk (CrossE).hom)
      (Coord.ofMat (X := ⟨_⟩ ⊗ ⟨_⟩) (Y := ⟨_⟩ ⊗ ⟨_⟩) (d.F.exchange false true).exchange) := by
  rw [d.twist.trans M.family_twist.symm]
  exact cellCross_readsPair M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record
