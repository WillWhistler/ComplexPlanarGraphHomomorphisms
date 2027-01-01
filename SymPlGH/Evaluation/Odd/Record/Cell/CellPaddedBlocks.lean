module

public import SymPlGH.Evaluation.Odd.Record.PaddedCopyMembers
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso

/-!
# The checkerboard block projections of the padded passage of the left shore at the cell (Lemma 15.16)

Lemma 15.16 (the padding: the passage of the padding is natural for the COPY of `D_L`,
with genuine unitary mates and the unit flip), Lemma 13.4, Lemma 15.16 (the argument also works for one slot of each
sort kept last together).

* `ShoreHost.corner_adj_k_mul`, `ShoreHost.corner_adj_k_unit`: the adjoint of the isometry `k` of the corner
  `D = p calA` carries the product and the unit of `calA` to those of `D`.
* `cell_padPass_carrierBlocks`: at an outer opening whose last two slots carry the cell, for a carrier `T` read as a
  range with a range-actual unitary passage of the descended probe of the left shore, natural for its product and
  unit, the restricted full-frame padded passage `c^A` has checkerboard block projections; the product and the unit of
  `calA = F(D_L)` are the openings of the coordinate COPY and of the column of ones of `D_L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains.ShoreHost

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {A : EndAlgebra d} (H : ShoreHost A)

/-- **The adjoint of the isometry of the corner `D = p calA` carries the product of `calA` to that of `D`.** -/
theorem corner_adj_k_mul :
    H.cA.mul ≫ d.adjoint H.k = (d.adjoint H.k ⊗ₘ d.adjoint H.k) ≫ H.corner.DF.mul := by
  rw [MonoidalCategory.tensorHom_def]
  exact (positionSplit H.cA H.p H.hpA H.k H.kiso H.krange).retract.hmul.symm.trans (Category.assoc _ _ _).symm

/-- **The adjoint of the isometry of the corner `D = p calA` carries the unit of `calA` to that of `D`.** -/
theorem corner_adj_k_unit : H.cA.unit ≫ d.adjoint H.k = H.corner.DF.unit := rfl

/-- **The three squares of a map `j` equal to the isometry `k` of the corner `D = p calA`** (for instance `k` followed
by an identity): `j^*` carries the product and the unit of `calA` to those of `D`, and `j` is multiplicative. -/
theorem corner_squares_of_eq {j : H.E ⟶ H.cA.obj} (hj : j = H.k) :
    H.cA.mul ≫ d.adjoint j = (d.adjoint j ⊗ₘ d.adjoint j) ≫ H.corner.DF.mul ∧
      H.corner.DF.mul ≫ j = (j ⊗ₘ j) ≫ H.cA.mul ∧ H.cA.unit ≫ d.adjoint j = H.corner.DF.unit := by
  subst hj
  exact ⟨H.corner_adj_k_mul, H.corner_k_mul, H.corner_adj_k_unit⟩

end SymPlGH.Evaluation.Odd.Chains.ShoreHost

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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

/-- **The checkerboard block projections of the padded passage of the left shore at the cell** (Lemmas 13.4 and 15.16):
for a carrier `T` of the cell read as a range `rT`, a range-actual unitary passage `F` of the descended probe of the
left shore through `T`, natural for its product and unit, and a splitting `ι` of the range `E_T` of `Z_T = (M ⊗ T) ⊗
Mᵛ`, the restricted full-frame padded passage `c^A` of `padPass χ χ' F` has checkerboard block projections. -/
theorem cell_padPass_carrierBlocks (h_vv : V * Vᴴ = 1) {T : BimCat (cornerRefFrobenius hV)}
    (rT : ReadWords.RangeLetterData
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) T)
    (Fm : (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read (.P false) ⊗ T ⟶
      T ⊗ (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read (.P false))
    (hr' : RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _
        (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (.P false))
        rT)
      (rangeTensor _ rT
        (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          (.P false))) Fm)
    (ur : Fm ≫ BimCat.bimMonoidalDagger.adjoint Fm = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fm ≫ Fm = 𝟙 _)
    (hmulF : MoritaDict.Rel (MoritaDict.tens Fm Fm) Fm
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.mulP
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.mulP)
    (hunitF : MoritaDict.Rel (MoritaDict.unitDict T) Fm
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.unitP
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy _ (rangeTensor _ (rangeTensor _
      (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (.M false))
        rT)
      (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        (.Md false))).base) K ℂ}
    (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = padRangeMember _ (rangeTensor _ (rangeTensor _
      (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (.M false))
        rT)
      (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        (.Md false)))) :
    CheckerboardBlockProjections
      (Fine.rangePass (S.outer.framePassage
          (Fine.wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
            (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              (.D false)).base) O.sort)
        (padPassMember (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
            xfer C positive conj keep roots finite O.sort)
          (rangeTensor _ (rangeTensor _
            (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              (.M false)) rT)
            (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
              (.Md false)))
          (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
            (.D false))
          (Chains.padPass BimCat.bimMonoidalDagger
            ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.chiL
            (Chains.evMate (A := ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.A)
              ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.X.chiL)
            Fm)) ι) := by
  have hg := Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic
  have hη := hom_onesCol M.DL M.DL_rowUnit
  have e : (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).cA.mul =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (v := .letter (Sum.inr false)) hg :=
    (letterMul_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp hg hη pDL
      (passesCarrier_tensor O.res hV hp _ _ pDL pDL)).trans
      (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (a := Sum.inr false) (b := Sum.inr false) (c := Sum.inr false) hg).symm
  have eu : (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).cA.unit =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .empty) (v := .letter (Sum.inr false)) hη :=
    (letterUnit_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp hg hη pDL
      (passesCarrier_unitC O.res hV hp)).trans
      (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (c := Sum.inr false) hη).symm
  have hjμ := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .letter (Sum.inr false)) hg (leftFineCopy_mem M xfer conj keep)
  have hjη := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .empty) (v := .letter (Sum.inr false)) hη (leftFineUnit_mem M roots)
  have hj : (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      (.D false)).j = (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).k :=
    Category.comp_id _
  have sq := ShoreHost.corner_squares_of_eq (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL
    pAR pL1 pLv (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)) hj
  exact (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.chainPadding_rangeBlocks
    (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) false
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).endUnit
    (M.leftSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort true r₀) pL1) rT Fm hr' ur hmulF hunitF
    (cell_D_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).hpA
    (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).cA.mul
    sq.1 sq.2.1 (baseHom_mem_of_eq _ e hjμ)
    (fullMember_wordHom (P := baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
      (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (v := .letter (Sum.inr false))
      (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hg e (baseHom_mem_of_eq _ e hjμ))
    M.DL_magic
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).cA.unit
    sq.2.2 (baseHom_mem_of_eq _ eu hjη)
    (fullMember_wordHom (P := baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)))
      (u := .empty) (v := .letter (Sum.inr false))
      (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hη eu (baseHom_mem_of_eq _ eu hjη))
    M.DL_rowUnit iso range

end SymPlGH.Evaluation.Odd.Record
