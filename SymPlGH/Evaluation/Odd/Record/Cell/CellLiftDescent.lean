module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDescent
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairAlphabet
public import SymPlGH.Evaluation.Odd.Chains.LiftPad
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passages of the lifts through the probes at the cell descend through the pads (Section 15)

Lemma 15.16.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, for a family of total-zero lifts of the two
probes of the cell under the anchor rule of Lemma 15.16 (`Alpha.liftFamily` over the anchored realizations of the cell):

* `cellSide_pad`: **the chain of each probe on the pad `S = eW` of the matching cut**, in the words with the projection
  letters: the Morita factor restricted to the pad after the adjoint seed gauge;
* `cellLiftPow_descent`: **the passage of a lift through a probe, extended to the power of the probe of the lift,
  descends through the pads**: its compression by the gauges, tensored with the pad, is carried by the cabled
  restricted Morita factors to the passage on the pad.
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
  RNatCell.Notation.uW RNatCell.Notation.χW Notation.UReal_cellJ Notation.Hut_cellJ

/-- The pad `S = eW` of the matching cut as a word with the projection letters. -/
abbrev cellPadLetW : ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read) := .letter (Sum.inr (LetM))

/-- The cut probe of each shore as a word with the projection letters. -/
abbrev cellCutLetW (b : Bool) : ReadWords.Words (ReadWords.extRead (actc) (Pre).toShores.read) :=
  .letter (Sum.inl (.D b))

/-- **The seed gauge of each probe** as a map of words with the projection letters. -/
def cellGaugeW : ∀ b : Bool, (DW) b ⟶ ((ExtC).side b).probe.obj
  | false => InducedCategory.homMk (SDc false).G.gauge
  | true => InducedCategory.homMk (SDc true).G.gauge

/-- **The Morita factor of each probe restricted to the pad of the matching cut**, as a map of words. -/
def cellChiW : ∀ b : Bool, (DW) b ⊗ (EW) ⟶ (EW) ⊗ ((ExtC).side b).probe.obj
  | false => InducedCategory.homMk (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
  | true => InducedCategory.homMk (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))

/-- **The chain of each probe on the pad of the matching cut**, in the words with the projection letters (Lemma 15.16):
the Morita factor restricted to the pad `S = eW`, after the adjoint seed gauge. -/
theorem cellSide_pad (b : Bool) :
    (((ExtC).side b).probe.obj ◁ (jW)) ≫ (((ExtC).side b).letterPassage false).map =
      ((EDagC).adjoint ((uW) b) ▷ (EW)) ≫ (χW) b ≫ ((jW) ▷ ((ExtC).side b).probe.obj) := by
  cases b
  · ext1
    have eR := cellExtSide_toW_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw
    simp only [InducedCategory.comp_hom, ReadWords.whiskerLeft_hom, ReadWords.whiskerRight_hom,
      ReadWords.dagger_adjoint_hom, eR]
    exact cellChain_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false
  · ext1
    have eR := cellExtSide_toW_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw
    simp only [InducedCategory.comp_hom, ReadWords.whiskerLeft_hom, ReadWords.whiskerRight_hom,
      ReadWords.dagger_adjoint_hom, eR]
    exact cellChain_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true

/-- The pad inclusion is an isometry. -/
theorem cellPadJ_iso : (jW) ≫ (EDagC).adjoint (jW) = 𝟙 (EW) := by
  ext1
  exact ReadWords.projJ_iso (LetM)

/-- The gauges of the cell are isometries. -/
theorem cellGaugeW_iso (b : Bool) : (uW) b ≫ (EDagC).adjoint ((uW) b) = 𝟙 _ := by
  cases b <;> ext1
  · exact (SDc false).G.gauge_isometry
  · exact (SDc true).G.gauge_isometry

variable {Ξ : Type} {side : Ξ → Bool} (X : ∀ x, TotalZeroLift ((ExtC).side (side x)))
  (fix : ∀ x, ((ExtC).side (side x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (side x)).unitPow (X x).n)
  (law : ∀ x, Alpha.AnchorLaw (X x).wordPassage)

open scoped Notation.LF

/-- **The passage of a lift through a probe at the cell, extended to the power of the probe of the lift**: the letter
of the lift `x` at the probe `c` of the anchored alphabet of the cell, conjugated by the inclusion of the lift. -/
def cellLiftPow (x : Ξ) (c : Bool) :
    ((ExtC).side (side x)).power (X x).n ⊗ ((ExtC).side c).probe.obj ⟶
      ((ExtC).side c).probe.obj ⊗ ((ExtC).side (side x)).power (X x).n :=
  ((EDagC).adjoint (X x).incl ▷ ((ExtC).side c).probe.obj) ≫ ((LF).letters x (.inr (.inl c))).map ≫
    (((ExtC).side c).probe.obj ◁ (X x).incl)

/-- **The passage of a lift through a probe descends through the pads of the matching cut** (Lemma 15.16: both sides
intertwine the passage through `eW`): its compression by the gauges of the power of the probe
of the lift and of the probe passed, tensored with the pad `S = eW`, is carried by the cabled restricted Morita factors
to the passage on the pad. -/
theorem cellLiftPow_descent (x : Ξ) (c : Bool) :
    (((powGauge ((ExtC).side (side x)) ((uW) (side x)) (X x).n ⊗ₘ (uW) c) ≫
        cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law
          x c ≫
        ((EDagC).adjoint ((uW) c) ⊗ₘ (EDagC).adjoint (powGauge ((ExtC).side (side x)) ((uW) (side x)) (X x).n))) ▷
          (EW)) ≫
      padPair ((χW) c) (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n) =
    padPair (powChi ((ExtC).side (side x)) ((χW) (side x)) (X x).n) ((χW) c) ≫
      ((EW) ◁ cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X
        fix law x c) :=
  descent_of_natural (((ExtC).side (side x)).powerPassage false (X x).n) ((ExtC).side c).toW
    (cellPadJ_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (powGauge_iso ((ExtC).side (side x))
      (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side x))
      (X x).n)
    (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c)
    (powerPassage_pad ((ExtC).side (side x))
      (cellSide_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side x))
      (X x).n)
    (cellSide_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c)
    (Alpha.liftLetterPow_objNatural _ _ X _ fix _ law x c)

end SymPlGH.Evaluation.Odd.Record
