module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftDescent
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossReads
public import SymPlGH.Evaluation.Odd.Fine.PresentedPowers
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passages of the lifts through the probes at the cell are read by the presentations (Section 15)

Lemma 15.16.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`:

* `presCutJ`, `naturalPres_presCutJ`, `cellPadJ_presentsL`: the padded presentations of the two probes of the cell are
  presented by the natural presentations of their cuts, with the restricted Morita factors;
* `cellChiW_unitary`: the restricted Morita factors are unitary in the words;
* `cellLiftPow_reads`: **the passage of a lift through a probe, extended to the power of the probe of the lift, is read
  by the padded presentations of the power and of the probe** as any reading `T` of its gauge compression by the
  presentations of the cuts; `cellLiftLetter_reads`: the passage of the lift itself, read by the presentations of the
  lift (`PaddingPresentations.lift`) as that reading compressed by the coordinate isometry of the lift.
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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre Notation.actc Notation.ExtC Notation.WdC Notation.EDagC_2 Notation.Wc_cellJ Notation.PRC
  Notation.LetM RNatCell.Notation.IM RNatCell.Notation.SDc Notation.cutE Notation.EW Notation.jW RNatCell.Notation.DW
  RNatCell.Notation.uW RNatCell.Notation.χW Notation.UReal_cellJ Notation.Hut_cellJ Notation.PJ Notation.rlc RNatCell.Notation.Pc
  RNatCell.Notation.passc RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR
  RNatCell.Notation.IH Notation.LetH

/-- The free presentations of the cut of each probe of the cell. -/
def presCutJ : ∀ (b : Bool) (Z : BimCat (cornerRefFrobenius hV)),
    Matrix ((PJ b).Xo.ι × Z.bim.ι)
      (Fin (BimCat.bc (SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Pre).toShores.read) ((DW) b))
        Z).d) ℂ
  | false => fun Z => presentCut O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base) Z
      ((passc) (rlc (.D false)).base) (hostc).k
  | true => fun Z => presentCut O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base) Z
      ((passc) (rlc (.D true)).base) (hostR).k

/-- The cut presentations of the lifts are natural. -/
theorem naturalPres_presCutJ (b : Bool) :
    NaturalPres O.res hV (presCutJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw b) := by
  cases b
  · intro Z Z' f
    exact presentCut_natural O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base) Z ((passc) (rlc (.D false)).base)
      (hostc).k f
  · intro Z Z' f
    exact presentCut_natural O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base) Z ((passc) (rlc (.D true)).base)
      (hostR).k f

/-- **The padded presentations of the probes of the cell are presented by the presentations of their cuts**, with the
restricted Morita factors. -/
theorem cellPadJ_presentsL (b : Bool) :
    PresentsL O.res hV (PJ b)
      (presCutJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b)
      ((χW) b).hom := by
  cases b
  · exact wordPadding_presentsL (read := ReadWords.extRead (actc) (Pre).toShores.read) (m := Sum.inr (LetM))
      (h := Sum.inr (LetH)) (x := Sum.inl (.P false)) O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base)
      ((passc) (rlc (.D false)).base) (hostc).k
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
      (hostc).kiso (hostc).krange (hostc).hpA
      (unitLeft_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
        (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
        (SDc false).M_supp)
      (unitRight_eq_id_of_iso (d := BimCat.bimMonoidalDagger)
        (cellPadIH_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
        (unitRight_Md (hsdc) (SDc false).M_supp))
      (fun e => cellPad_left_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
      (fun e => cellPad_right_cancel M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ e)
  · exact wordPadding_presentsL (read := ReadWords.extRead (actc) (Pre).toShores.read) (m := Sum.inr (LetM))
      (h := Sum.inr (LetH)) (x := Sum.inl (.P true)) O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base)
      ((passc) (rlc (.D true)).base) (hostR).k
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
      (hostR).kiso (hostR).krange (hostR).hpA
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

/-- The restricted Morita factors are unitary in the words. -/
theorem cellChiW_unitary (b : Bool) :
    (χW) b ≫ (EDagC).adjoint ((χW) b) = 𝟙 _ ∧ (EDagC).adjoint ((χW) b) ≫ (χW) b = 𝟙 _ := by
  cases b
  · exact ⟨by ext1; exact (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ hl₀ r₀ hr₀ false).1,
      by ext1; exact (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ false).2⟩
  · exact ⟨by ext1; exact (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ hl₀ r₀ hr₀ true).1,
      by ext1; exact (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ true).2⟩

variable {Ξ : Type} {side : Ξ → Bool} (X : ∀ x, TotalZeroLift ((ExtC).side (side x)))
  (fix : ∀ x, ((ExtC).side (side x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (side x)).unitPow (X x).n)
  (law : ∀ x, Alpha.AnchorLaw (X x).wordPassage)

open scoped Notation.LF


variable (A : Bool → BimCat (cornerRefFrobenius hV))
  (a : ∀ b, A b ⟶ SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Pre).toShores.read) ((DW) b))
  (ha : ∀ b, a b ≫ BimCat.bimMonoidalDagger.adjoint (a b) = 𝟙 (A b))
  (habs : ∀ b, (BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr
    (LetM)) = 𝟙 _)

/-- **The presentations of the matching corners of the cut letters**: those of the cuts after the corner maps. -/
def presCornerJ (b : Bool) (Z : BimCat (cornerRefFrobenius hV)) :=
  presCutJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b Z * BimCat.tmat
    (N := Z) (N' := Z) (BimCat.mat (a b)) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)

/-- The corner presentations of the lifts are natural. -/
theorem naturalPres_presCornerJ (b : Bool) : NaturalPres O.res hV (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1
  pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a b) :=
  naturalPres_corner O.res hV (naturalPres_presCutJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw b) (a b)

include habs in
/-- The chart of the cell absorbs the range of the lift. -/
theorem cellChiW_absorb (b : Bool) :
    ((BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr (LetM))) ≫
      ((χW) b).hom = ((χW) b).hom := by
  rw [habs b, Category.id_comp]

include habs in
/-- **The padded presentations of the probes of the cell are presented by the presentations of the matching corners of
their cuts**, with the Morita factors restricted to the corners. -/
theorem cellPadJ_presentsL_corner (b : Bool) :
    PresentsL O.res hV (PJ b) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw A a b) ((a b ▷ ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr (LetM))) ≫ ((χW) b).hom) :=
  presentsL_corner O.res hV (cellPadJ_presentsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw b) (a b) (cellChiW_absorb M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw A a habs b)

/-- **The gauge compression of the passage of a lift through a probe**, on the cut letters. -/
def cellLiftCut (x : Ξ) (c : Bool) :=
  ((powGauge ((ExtC).side (side x)) ((uW) (side x)) (X x).n ⊗ₘ (uW) c) ≫
    cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law x c ≫
    ((EDagC).adjoint ((uW) c) ⊗ₘ (EDagC).adjoint (powGauge ((ExtC).side (side x)) ((uW) (side x)) (X x).n))).hom

/-- **The corner value of the passage of a lift through a probe**: its gauge compression on the matching corners of the
cut letters. -/
def cellLiftCorner (x : Ξ) (c : Bool) :=
  (letterPow O.res hV (a (side x)) (X x).n ⊗ₘ a c) ≫ cellLiftCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law x c ≫
    (BimCat.bimMonoidalDagger.adjoint (a c) ⊗ₘ BimCat.bimMonoidalDagger.adjoint (letterPow O.res hV (a (side x)) (X
      x).n))

include ha habs in
set_option maxHeartbeats 240000 in
/-- **The passage of a lift through a probe, extended to the power of the probe of the lift, is read by the padded
presentations** of the power and of the probe as any reading of its corner value by the presentations of the matching
corners of the cuts (Lemma 15.16). -/
theorem cellLiftPow_reads (x : Ξ) (c : Bool)
    {T : Matrix ((PJ c).Xo.ι × (Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).Xo.ι)
      ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side (side x)) (PJ (side x)) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a (side x)) (X x).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a c)
        (cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
        law A a x c) T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor
        (Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c)
        (Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n))
      (cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law x
        c)
      (Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T) := by
  have uPow := powChi_unitary (d := EDagC) ((ExtC).side (side x))
    (cellChiW_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side
      x)) (X x).n
  have uc := cellChiW_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c
  have hD : (cellLiftCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
    law x c ▷ ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr (LetM))) ≫
        padPair ((χW) c).hom (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom =
      padPair (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom ((χW) c).hom ≫
        (ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr (LetM)) ◁ (cellLiftPow M xfer O hV hp pDL pAR pL1 pLv
          pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law x c).hom) :=
    congrArg InducedCategory.Hom.hom (cellLiftPow_descent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw X fix law x c)
  have hu₁ : (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom ≫
        BimCat.bimMonoidalDagger.adjoint (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom ≫
        (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom uPow.1, congrArg InducedCategory.Hom.hom uPow.2⟩
  have hu₂ : ((χW) c).hom ≫ BimCat.bimMonoidalDagger.adjoint ((χW) c).hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint ((χW) c).hom ≫ ((χW) c).hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom uc.1, congrArg InducedCategory.Hom.hom uc.2⟩
  have hq : ((InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (a (side x)) ≫ a (side x)) :
      (DW) (side x) ⟶ (DW) (side x)) ▷ (EW)) ≫ (χW) (side x) = (χW) (side x) := by
    ext1
    exact cellChiW_absorb M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a
      habs (side x)
  have hpow : ((BimCat.bimMonoidalDagger.adjoint (letterPow O.res hV (a (side x)) (X x).n) ≫
      letterPow O.res hV (a (side x)) (X x).n) ▷ ReadWords.extRead (actc) (Pre).toShores.read (Sum.inr (LetM))) ≫
        (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom =
      (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n).hom := by
    rw [letterPow_proj]
    exact congrArg InducedCategory.Hom.hom (powChi_absorb O.res hV ((ExtC).side (side x)) hq (X x).n)
  have hc := cellChiW_absorb M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
    a habs c
  refine tensor_mix_readsL O.res hV
    (presentsL_pow O.res hV ((ExtC).side (side x)) (PJ (side x)) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a (side x))
      (cellPadJ_presentsL_corner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw A a habs (side x)) (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw A a (side x)) (X x).n)
    (cellPadJ_presentsL_corner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      A a habs c)
    (naturalPres_pow O.res hV ((ExtC).side (side x)) (PJ (side x)) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a (side x))
      (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        A a (side x)) (X x).n)
    (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
      a c) hT ?_
  intro W
  exact corner_padLeftMapMix_descent BimCat.bimMonoidalDagger hu₁ hu₂ (letterPow_iso O.res hV (ha (side x)) (X x).n)
    (ha c) hpow hc hD (cornerChi_corner O.res hV ((ExtC).side (side x)) (a (side x)) ((χW) (side x)) (X x).n) rfl W _

set_option maxHeartbeats 1400000 in
/-- The passage of a lift through a probe is its extension to the power conjugated back by the inclusion. -/
theorem cellLiftPow_letter (x : Ξ) (c : Bool) :
    ((X x).incl ▷ ((ExtC).side c).probe.obj) ≫
        cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law
          x c ≫ (((ExtC).side c).probe.obj ◁ (EDagC).adjoint (X x).incl) =
      ((LF).letters x (.inr (.inl c))).map := by
  simp only [cellLiftPow, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, (X x).incl_iso,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  erw [← MonoidalCategory.whiskerLeft_comp, (X x).incl_iso, MonoidalCategory.whiskerLeft_id, Category.comp_id]

include ha habs in
set_option maxHeartbeats 1400000 in
/-- **The passage of a lift through a probe is read by the padded presentations of the lift and of the probe**: as the
reading `T` of its gauge compression, compressed by the coordinate isometry `u` of the lift (Section 15). -/
theorem cellLiftLetter_reads (x : Ξ) (c : Bool) {Xo : SymPlGH.Evaluation.Frames.Coord}
    (u : Xo ⟶ (Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).Xo)
    (uiso : u ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u = 𝟙 Xo)
    (hL : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Pre).toShores.read)).map
      ((.letter (Sum.inr (LetM)) ◁ ((X x).proj ▷ A)) ▷ .letter (Sum.inr (LetH))) =
      ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).presL A).hom ≫
        ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u ≫ u) ▷ _) ≫
        ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).presL A).inv)
    (hR : ∀ A, (BimCat.wordCoordReading (ReadWords.extRead (actc) (Pre).toShores.read)).map
      ((.letter (Sum.inr (LetM)) ◁ (A ◁ (X x).proj)) ▷ .letter (Sum.inr (LetH))) =
      ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).presR A).hom ≫
        (_ ◁ (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u ≫ u)) ≫
        ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).presR A).inv)
    {T : Matrix ((PJ c).Xo.ι × (Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).Xo.ι)
      ((Detectors.PaddingPresentations.power ((ExtC).side (side x)) (PJ (side x)) (X x).n).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side (side x)) (PJ (side x)) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a (side x)) (X x).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a c)
        (cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
        law A a x c) T) :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor
        (Detectors.PaddingPresentations.lift (PJ (side x)) (X x) u uiso hL hR) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c)
        (Detectors.PaddingPresentations.lift (PJ (side x)) (X x) u uiso hL hR))
      ((LF).letters x (.inr (.inl c))).map
      ((u ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T ≫
        ((PJ c).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint u)) := by
  rw [← cellLiftPow_letter M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X
    fix law x c]
  exact readsL₂_conj_pass (PJ c) (readsL₂_restrict_incl _ (X x).incl (X x).incl_iso u uiso hL hR)
    (readsL₂_restrict_adj _ (X x).incl (X x).incl_iso u uiso hL hR)
    (cellLiftPow_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
      law A a ha habs x c hT)

end SymPlGH.Evaluation.Odd.Record
