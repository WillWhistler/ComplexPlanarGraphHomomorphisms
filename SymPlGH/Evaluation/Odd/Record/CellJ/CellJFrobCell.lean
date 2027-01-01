module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFrob
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Frobenius identity of the comparison code at the cell (Lemma 15.17)

Lemma 15.17 (the Frobenius identities hold summand by summand; faithful descent transfers
these identities).

* `RangeFrobenius.frobenius_whisker_of_range`, `RangeFrobenius.frobenius_whisker_smul`: the Frobenius identity of a
  product supported on the range of a self-adjoint idempotent, in the form restricted to the range, is the whiskered
  Frobenius identity, and the whiskered identity is kept by scaling the product;
* `FineCut.cJMulR_frobenius`: on the carriers of a fine cut the product between the range projections satisfies
  the Frobenius identity on the range, opened from the fine level (`CutVacuumCentre.jRangeMul_frobenius`);
* `cJMulCut_frobenius_cell`: **the product between the range projections at the cell satisfies the Frobenius
  identity on the range**, read from the carriers;
* `cJMul_frobenius_cell`: **the product of the comparison code at the cell satisfies the whiskered Frobenius identity**,
  the input `hfrob` of `cellJRangeFrob`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (D : MonoidalDagger C)

private theorem adjoint_tensorHom_whisker {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

/-- **The Frobenius identity on the range is the whiskered Frobenius identity** for a product `(P ⊗ P) m₀ P`
supported on the range of a self-adjoint idempotent `P`. -/
theorem frobenius_whisker_of_range {H : C} {P : H ⟶ H} (idem : P ≫ P = P) (sa : D.adjoint P = P)
    (m₀ : H ⊗ H ⟶ H)
    (h : (P ⊗ₘ D.adjoint ((P ⊗ₘ P) ≫ m₀ ≫ P)) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ H H H).inv) ≫
        (((P ⊗ₘ P) ≫ m₀ ≫ P) ⊗ₘ P) = ((P ⊗ₘ P) ≫ m₀ ≫ P) ≫ D.adjoint ((P ⊗ₘ P) ≫ m₀ ≫ P)) :
    (H ◁ D.adjoint ((P ⊗ₘ P) ≫ m₀ ≫ P)) ≫ (α_ H H H).inv ≫ (((P ⊗ₘ P) ≫ m₀ ≫ P) ▷ H) =
      ((P ⊗ₘ P) ≫ m₀ ≫ P) ≫ D.adjoint ((P ⊗ₘ P) ≫ m₀ ≫ P) := by
  have pp : (P ⊗ₘ P) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, idem]
  have m1 : (P ⊗ₘ P) ≫ ((P ⊗ₘ P) ≫ m₀ ≫ P) = (P ⊗ₘ P) ≫ m₀ ≫ P := by rw [← Category.assoc, pp]
  have m1' : (𝟙 H ⊗ₘ P) ≫ ((P ⊗ₘ P) ≫ m₀ ≫ P) = (P ⊗ₘ P) ≫ m₀ ≫ P := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, idem]
  have m1'' : (P ⊗ₘ 𝟙 H) ≫ ((P ⊗ₘ P) ≫ m₀ ≫ P) = (P ⊗ₘ P) ≫ m₀ ≫ P := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, idem]
  generalize (P ⊗ₘ P) ≫ m₀ ≫ P = m at m1 m1' m1'' h ⊢
  have a1 : D.adjoint m ≫ (P ⊗ₘ P) = D.adjoint m := by
    have e := congrArg D.adjoint m1
    rw [D.adjoint_comp, adjoint_tensorHom_whisker, sa] at e
    exact e
  generalize D.adjoint m = a at a1 h ⊢
  calc (H ◁ a) ≫ (α_ H H H).inv ≫ (m ▷ H)
      = (𝟙 H ⊗ₘ a) ≫ (α_ H H H).inv ≫ (m ⊗ₘ 𝟙 H) := by rw [id_tensorHom, tensorHom_id]
    _ = (𝟙 H ⊗ₘ a) ≫ (𝟙 H ⊗ₘ (P ⊗ₘ P)) ≫ (α_ H H H).inv ≫ (m ⊗ₘ 𝟙 H) := by
        rw [← Category.assoc (𝟙 H ⊗ₘ a) (𝟙 H ⊗ₘ (P ⊗ₘ P)), tensorHom_comp_tensorHom, Category.id_comp, a1]
    _ = (𝟙 H ⊗ₘ a) ≫ (α_ H H H).inv ≫ (((𝟙 H ⊗ₘ P) ⊗ₘ P) ≫ (m ⊗ₘ 𝟙 H)) := by
        rw [associator_inv_naturality_assoc]
    _ = (𝟙 H ⊗ₘ a) ≫ (α_ H H H).inv ≫ (m ⊗ₘ P) := by
        rw [tensorHom_comp_tensorHom, m1', Category.comp_id]
    _ = (𝟙 H ⊗ₘ a) ≫ (α_ H H H).inv ≫ (((P ⊗ₘ 𝟙 H) ⊗ₘ 𝟙 H) ≫ (m ⊗ₘ P)) := by
        rw [tensorHom_comp_tensorHom, m1'', Category.id_comp]
    _ = (𝟙 H ⊗ₘ a) ≫ (P ⊗ₘ (𝟙 H ⊗ₘ 𝟙 H)) ≫ (α_ H H H).inv ≫ (m ⊗ₘ P) := by
        rw [associator_inv_naturality_assoc]
    _ = (P ⊗ₘ a) ≫ (α_ H H H).inv ≫ (m ⊗ₘ P) := by
        rw [id_tensorHom_id, ← Category.assoc (𝟙 H ⊗ₘ a) (P ⊗ₘ 𝟙 (H ⊗ H)), tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id]
    _ = (P ⊗ₘ a) ≫ ((P ⊗ₘ (P ⊗ₘ P)) ≫ (α_ H H H).inv) ≫ (m ⊗ₘ P) := by
        rw [Category.assoc (P ⊗ₘ (P ⊗ₘ P)), ← Category.assoc (P ⊗ₘ a) (P ⊗ₘ (P ⊗ₘ P)), tensorHom_comp_tensorHom, idem,
          a1]
    _ = m ≫ a := h

/-- **The whiskered Frobenius identity is kept by scaling the product.** -/
theorem frobenius_whisker_smul {H : C} (m : H ⊗ H ⟶ H) (s : ℂ)
    (h : (H ◁ D.adjoint m) ≫ (α_ H H H).inv ≫ (m ▷ H) = m ≫ D.adjoint m) :
    (H ◁ D.adjoint (s • m)) ≫ (α_ H H H).inv ≫ ((s • m) ▷ H) = (s • m) ≫ D.adjoint (s • m) := by
  rw [LinearMap.map_smulₛₗ, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, h, smul_smul, smul_smul, mul_comm]

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- The matrix of the Frobenius composite on the range, from the matrices of the projection and the product. -/
def frobMatL {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (Y : Matrix ι (ι × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  ((Y ⊗ₖ A) * (Frames.Coord.permMatrix (Equiv.prodAssoc ι ι ι).symm * (A ⊗ₖ (A ⊗ₖ A)))) * (A ⊗ₖ Yᴴ)

/-- The matrix of the product after its adjoint. -/
def frobMatR {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Matrix ι (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Yᴴ * Y

/-- The matrix of the Frobenius composite of coordinates. -/
theorem coord_frobMatL {X : Frames.Coord} (a : X ⟶ X) (y : X ⊗ X ⟶ X) :
    Frames.Coord.mat ((a ⊗ₘ Frames.Coord.dagger.adjoint y) ≫ ((a ⊗ₘ (a ⊗ₘ a)) ≫ (α_ X X X).inv) ≫ (y ⊗ₘ a)) =
      frobMatL (Frames.Coord.mat a) (Frames.Coord.mat y) := rfl

/-- The matrix of a product of coordinates after its adjoint. -/
theorem coord_frobMatR {X : Frames.Coord} (y : X ⊗ X ⟶ X) :
    Frames.Coord.mat (y ≫ Frames.Coord.dagger.adjoint y) = frobMatR (Frames.Coord.mat y) := rfl

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **On the carriers of a fine cut the product between the range projections satisfies the Frobenius identity on
the range**, opened from the fine level. -/
theorem cJMulR_frobenius :
    (c.cJRange ⊗ₘ PassedCarrier.adj c.cJMulR) ≫ ((c.cJRange ⊗ₘ (c.cJRange ⊗ₘ c.cJRange)) ≫
        (α_ (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).inv) ≫ (c.cJMulR ⊗ₘ c.cJRange) =
      c.cJMulR ≫ PassedCarrier.adj c.cJMulR := by
  have hJ := c.opens_jUncutRange
  have hM := (hJ.tensor hJ).comp (c.opens_pairMulRaw.comp hJ)
  have h1 := (hJ.tensor hM.adjoint).comp (((hJ.tensor (hJ.tensor hJ)).comp
    (Opens.associator_inv (c.strands.hostObj ⊗ c.strands.hostObj) (c.strands.hostObj ⊗ c.strands.hostObj)
      (c.strands.hostObj ⊗ c.strands.hostObj))).comp (hM.tensor hJ))
  have h2 := hM.comp hM.adjoint
  exact Opens.eq c.r_pos h1 h2 (c.vacuum.jRangeMul_frobenius c.pairsPass)

/-- The matrix form of the Frobenius identity of the product on the carriers. -/
theorem cJMulR_frobMat : Record.frobMatL (PassedCarrier.mat c.cJRange) (PassedCarrier.mat c.cJMulR) =
    Record.frobMatR (PassedCarrier.mat c.cJMulR) :=
  congrArg PassedCarrier.mat c.cJMulR_frobenius

end FineCut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Corner



without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.ΦRg

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.ΦMR

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.RawCut

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))


set_option maxHeartbeats 218000 in
/-- **The product between the range projections at the cell satisfies the Frobenius identity on the range**
(Lemma 15.17), read from the identity on the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cJMulCut_frobenius_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗
    (PJ false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    ((Rg) ⊗ₘ (EDagC).adjoint (RawCut)) ≫ (((Rg) ⊗ₘ ((Rg) ⊗ₘ (Rg))) ≫
        (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv) ≫ ((RawCut) ⊗ₘ (Rg)) =
      (RawCut) ≫ (EDagC).adjoint (RawCut) := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hYa := Detectors.PaddingPresentations.readsL₂_adjoint hY
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hYa)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_comp
      (Detectors.PaddingPresentations.readsL₂_tensor hR (Detectors.PaddingPresentations.readsL₂_tensor hR hR))
      (Detectors.PaddingPresentations.readsL₂_assoc_inv (QC2) (QC2) (QC2)))
      (Detectors.PaddingPresentations.readsL₂_tensor hY hR))
  have hRr := Detectors.PaddingPresentations.readsL₂_comp hY hYa
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hYc := (cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc).trans (congrArg PassedCarrier.mat c.cJMulR_eq_T.symm)
  refine readsL₂_eq_of_reading_eq hL hRr ?_
  exact (coord_frobMatL _ _).trans ((congrArg₂ frobMatL hjW hYc).trans (c.cJMulR_frobMat.trans
    ((congrArg frobMatR hYc).symm.trans (coord_frobMatR _).symm)))

set_option maxHeartbeats 275000 in
/-- **The product of the comparison code at the cell satisfies the whiskered Frobenius identity** (Lemma 15.17). -/
theorem cJMul_frobenius_cell (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hc : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JMul)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((JMul) ▷ ((Co) ⊗ (Co))) = (JMul) ≫ (EDagC).adjoint (JMul) := by
  have hLr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hv
  have hLc := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hidem := cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hLr hLc
  have hadj := cJRange_adjoint_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hLr hLc
  refine hc.elim fun _ h => ?_
  have hP := cJMulCut_frobenius_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hLr hLc h.1 h.2
  exact RangeFrobenius.frobenius_whisker_smul (EDagC) _ _
    (RangeFrobenius.frobenius_whisker_of_range (EDagC) hidem hadj _ hP)

end Corner

end SymPlGH.Evaluation.Odd.Record
