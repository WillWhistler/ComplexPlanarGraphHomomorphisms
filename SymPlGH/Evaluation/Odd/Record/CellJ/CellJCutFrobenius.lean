module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutReads
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusPlain
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Frobenius identity of the comparison code on the cut range at the cell (Lemma 15.17)

See Lemma 15.17.

* `Structure.frobenius_plain_smul`: the plain Frobenius identity passes to scalar multiples of the product.
* `Structure.frobenius_plain_of_reads`: a product read by coordinates whose coordinate product, on the range of a
  self-adjoint idempotent read by coordinates, satisfies the Frobenius identity with the range on the outer legs,
  satisfies the plain Frobenius identity.
* `cellJCutMulRaw_frobenius`, `cellJCutMul_frobenius`: **the product between the cut ranges at the cell
  satisfies the Frobenius identity**, read from the identity of the carriers of a fine cut, descended from the
  component; the scale `d_B k²` of the product does not matter.
* `cellJCutLaws_of_readsGram`: the laws of the comparison code on the cut range from the readings at the cell and
  the Gram.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

section Generic

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The plain Frobenius identity passes to scalar multiples of the product.** -/
theorem frobenius_plain_smul {A : C} {X Y : A ⊗ A ⟶ A} (s : ℂ) (hY : Y = s • X)
    (h : (A ◁ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ▷ A) = X ≫ d.adjoint X) :
    (A ◁ d.adjoint Y) ≫ (α_ A A A).inv ≫ (Y ▷ A) = Y ≫ d.adjoint Y := by
  subst hY
  have e : d.adjoint (s • X) = (starRingEnd ℂ) s • d.adjoint X := map_smulₛₗ _ _ _
  rw [e, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, h, smul_smul, smul_smul, mul_comm]

end Generic

section Reads

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : Detectors.PadCoordReading d} {Mp Hp A : C}
  {Pr : Detectors.PaddingPresentations κ Mp Hp A}

/-- **The plain Frobenius identity of a read product** from the identity of its coordinates with the range of a
self-adjoint idempotent on the outer legs, the inputs of the coordinate product lying in that range. -/
theorem frobenius_plain_of_reads {X : A ⊗ A ⟶ A} {ΦJ : Pr.Xo ⟶ Pr.Xo} {ΦX : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo}
    (hX : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor Pr Pr) Pr X ΦX)
    (idem : ΦJ ≫ ΦJ = ΦJ) (hJa : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦJ = ΦJ)
    (hin : (ΦJ ⊗ₘ ΦJ) ≫ ΦX = ΦX)
    (hF : (ΦJ ⊗ₘ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦX) ≫ ((ΦJ ⊗ₘ (ΦJ ⊗ₘ ΦJ)) ≫ (α_ _ _ _).inv) ≫
      (ΦX ⊗ₘ ΦJ) = ΦX ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦX) :
    (A ◁ d.adjoint X) ≫ (α_ A A A).inv ≫ (X ▷ A) = X ≫ d.adjoint X := by
  have hout : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦX ≫ (ΦJ ⊗ₘ ΦJ) =
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦX := by
    have hJa' : (SymPlGH.Evaluation.Frames.Coord.mat ΦJ)ᴴ = SymPlGH.Evaluation.Frames.Coord.mat ΦJ :=
      congrArg SymPlGH.Evaluation.Frames.Coord.mat hJa
    have hin' : SymPlGH.Evaluation.Frames.Coord.mat ΦX * (SymPlGH.Evaluation.Frames.Coord.mat ΦJ ⊗ₖ
        SymPlGH.Evaluation.Frames.Coord.mat ΦJ) = SymPlGH.Evaluation.Frames.Coord.mat ΦX :=
      congrArg SymPlGH.Evaluation.Frames.Coord.mat hin
    refine SymPlGH.Evaluation.Frames.Coord.hom_ext ?_
    change (SymPlGH.Evaluation.Frames.Coord.mat ΦJ ⊗ₖ SymPlGH.Evaluation.Frames.Coord.mat ΦJ) *
        (SymPlGH.Evaluation.Frames.Coord.mat ΦX)ᴴ = (SymPlGH.Evaluation.Frames.Coord.mat ΦX)ᴴ
    calc (SymPlGH.Evaluation.Frames.Coord.mat ΦJ ⊗ₖ SymPlGH.Evaluation.Frames.Coord.mat ΦJ) *
          (SymPlGH.Evaluation.Frames.Coord.mat ΦX)ᴴ =
        ((SymPlGH.Evaluation.Frames.Coord.mat ΦJ)ᴴ ⊗ₖ (SymPlGH.Evaluation.Frames.Coord.mat ΦJ)ᴴ) *
          (SymPlGH.Evaluation.Frames.Coord.mat ΦX)ᴴ := by rw [hJa']
      _ = (SymPlGH.Evaluation.Frames.Coord.mat ΦX * (SymPlGH.Evaluation.Frames.Coord.mat ΦJ ⊗ₖ
          SymPlGH.Evaluation.Frames.Coord.mat ΦJ))ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
      _ = (SymPlGH.Evaluation.Frames.Coord.mat ΦX)ᴴ := by rw [hin']
  have cP := frobenius_plain_of_range (d := SymPlGH.Evaluation.Frames.Coord.dagger) idem hin hout hF
  have r1 := Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_whiskerLeft Pr (Detectors.PaddingPresentations.readsL₂_adjoint hX))
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_assoc_inv Pr Pr Pr)
      (Detectors.PaddingPresentations.readsL₂_whiskerRight Pr hX))
  have r2 := Detectors.PaddingPresentations.readsL₂_comp hX (Detectors.PaddingPresentations.readsL₂_adjoint hX)
  exact Record.readsL₂_eq_of_reading_eq r1 r2 (congrArg SymPlGH.Evaluation.Frames.Coord.mat cP)

end Reads

section Keep

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A passage commuting with an idempotent below `T` keeps it after compression by `T`**:
`((e ▷ B) (T ▷ B) P (B ◁ T)) (B ◁ e) = (e ▷ B) (T ▷ B) P (B ◁ T)`. -/
theorem pass_keep_of_comm {A B : C} {e T : A ⟶ A} {P : A ⊗ B ⟶ B ⊗ A} (idem : e ≫ e = e) (heT : e ≫ T = e)
    (hc : (e ▷ B) ≫ P = P ≫ (B ◁ e)) :
    ((e ▷ B) ≫ ((T ▷ B) ≫ P ≫ (B ◁ T))) ≫ (B ◁ e) = (e ▷ B) ≫ ((T ▷ B) ≫ P ≫ (B ◁ T)) := by
  have h1 : (e ▷ B) ≫ (T ▷ B) = e ▷ B := by rw [← comp_whiskerRight, heT]
  have hL : ((e ▷ B) ≫ ((T ▷ B) ≫ P ≫ (B ◁ T))) ≫ (B ◁ e) = P ≫ (B ◁ e) := by
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      reassoc_of% heT, idem]
  have hR : (e ▷ B) ≫ ((T ▷ B) ≫ P ≫ (B ◁ T)) = P ≫ (B ◁ e) := by
    rw [← Category.assoc, h1, reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp, heT]
  rw [hL, hR]

end Keep

section KeepReads

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : Detectors.PadCoordReading d} {Mp Hp A B : C}
  {PrA : Detectors.PaddingPresentations κ Mp Hp A} {prB : Detectors.PaddingPresentations κ Mp Hp B}

/-- **A read passage keeps a read map** when the coordinate passage keeps its coordinates. -/
theorem pass_keep_of_reads {e : A ⟶ A} {P : A ⊗ B ⟶ B ⊗ A} {Φe : PrA.Xo ⟶ PrA.Xo}
    {ΦP : PrA.Xo ⊗ prB.Xo ⟶ prB.Xo ⊗ PrA.Xo} (he : Detectors.PaddingPresentations.ReadsL₂ PrA PrA e Φe)
    (hP : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor PrA prB)
      (Detectors.PaddingPresentations.tensor prB PrA) P ΦP)
    (hc : ((Φe ▷ prB.Xo) ≫ ΦP) ≫ (prB.Xo ◁ Φe) = (Φe ▷ prB.Xo) ≫ ΦP) :
    ((e ▷ B) ≫ P) ≫ (B ◁ e) = (e ▷ B) ≫ P :=
  Record.readsL₂_eq_of_reading_eq
    (Detectors.PaddingPresentations.readsL₂_comp
      (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight prB he) hP)
      (Detectors.PaddingPresentations.readsL₂_whiskerLeft prB he))
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight prB he) hP)
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat hc)

end KeepReads

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record



open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JCR_2

without_info_trees
open scoped Notation.JCM_2

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.PJ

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
open scoped Notation.Ev

without_info_trees
open scoped Notation.PXo

without_info_trees
open scoped Notation.UPr_2

without_info_trees
open scoped Notation.P3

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
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`r_(J,C)` keeps a read map of the pair of host letters** whose carrier coordinates are kept by the compressed
host cable of a fine cut. -/
theorem cellJPair3_keep_of (c : FineCut d.conjMirror)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) {e : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co)} {Φe : (PXo) ⊗ (PXo) ⟶ (PXo) ⊗ (PXo)}
    (he : Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) e Φe) {ec : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost}
    (hec : SymPlGH.Evaluation.Frames.Coord.mat Φe = PassedCarrier.mat ec)
    (hcar : ((ec ▷ c.cHost) ≫ ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) ≫
        (c.cHost ◁ ec) = (ec ▷ c.cHost) ≫ ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    ((e ▷ (Co)) ≫ (P3)) ≫ ((Co) ◁ e) = (e ▷ (Co)) ≫ (P3) := by
  obtain ⟨T, hT, hTc⟩ := hcab
  have hP := cellJPair3_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hT
  have wR := (SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight Φe (PXo)).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hec (rfl : (1 : Matrix (PXo).ι (PXo).ι ℂ) = 1)).trans
      (PassedCarrier.mat_whiskerRight ec c.cHost).symm)
  have wL := (SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft (PXo) Φe).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) (rfl : (1 : Matrix (PXo).ι (PXo).ι ℂ) = 1) hec).trans
      (PassedCarrier.mat_whiskerLeft c.cHost ec).symm)
  have eR := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hTc wR)).trans
    (PassedCarrier.mat_comp (ec ▷ c.cHost) ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))).symm
  have eL := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul wL eR)).trans
    (PassedCarrier.mat_comp ((ec ▷ c.cHost) ≫ ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)))
      (c.cHost ◁ ec)).symm
  exact Structure.pass_keep_of_reads he hP
    (SymPlGH.Evaluation.Frames.Coord.hom_ext (eL.trans ((congrArg PassedCarrier.mat hcar).trans eR.symm)))

end SymPlGH.Evaluation.Odd.Record
