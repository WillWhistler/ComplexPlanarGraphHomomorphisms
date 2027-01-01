module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadC
public import SymPlGH.Evaluation.Odd.Fine.PaddedProduct
public import SymPlGH.Evaluation.Odd.Structure.ShoreCutUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The presentations of the cut read the product and the unit of each probe (Lemma 15.16)

Lemma 15.16 (the free presentations of the cut probe, letter by letter),
Lemma 15.16 (the padding of the matching cut restricts that of each shore).

* `Shores.inlHom_liftProbe_mulP`, `Shores.inlHom_liftProbe_unitP`: the product and the unit of the probe of a shore in
  the words of the shores, read in words with more letters, are those of the descended probe;
* `Side.cut_mul_opened`: the product of the corner of a shore, carried by the corner isometry, is the opened COPY
  product of the fine carrier after the comparison of the openings (`ShoreHost.corner_k_mul`, `letterMul_eq`);
* `cellProbeMul`, `cellProbeUnit`: the product and the unit of the probe of each shore at the cell, on the words with
  the projection letters;
* `cellPadS_mul_reads`, `cellPadS_unit_reads`: **the padding of each shore reads them as the COPY product and the
  column of ones** of the points of the base word of the range of the probe (`Shores.extPadding_mul_readsL₂`,
  `Shores.extPadding_unit_readsL₂`, `pairPreAt_cut_unit_seed_left`/`_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d} {τ : Type}
  (Sh : Shores act' τ) (s : τ) {Ξ : Type} {B' : Ξ → C}

/-- **The product of the probe of a shore, read in words with more letters, is that of the descended probe.** -/
theorem Shores.inlHom_liftProbe_mulP :
    inlHom (B' := B') (Sh.liftProbe s).mulP = InducedCategory.homMk (Sh.sh s).S.X.mulP := by
  ext
  rw [inlHom_hom]
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (Sh.sh s).S.X.mulP ≫ 𝟙 _ = (Sh.sh s).S.X.mulP
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- **The unit of the probe of a shore, read in words with more letters, is that of the descended probe.** -/
theorem Shores.inlHom_liftProbe_unitP :
    inlHom (B' := B') (Sh.liftProbe s).unitP = InducedCategory.homMk (Sh.sh s).S.X.unitP := by
  ext
  rw [inlHom_hom]
  change 𝟙 _ ≫ (Sh.sh s).S.X.unitP ≫ 𝟙 _ = (Sh.sh s).S.X.unitP
  rw [Category.id_comp, Category.comp_id]

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace OddSupportPair.ShoreMatrices.Side

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} (σ : M.Side)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- **The product of the corner of a shore, carried by the corner isometry, is the opened COPY product** of the fine
carrier after the comparison of the openings (Lemma 15.16): `m_D k = (k ⊗ k) T F(Δ^*)`. -/
theorem cut_mul_opened (hi : O.sort i = σ.s) :
    (σ.shoreHost O hV hp i pD pA pW pWv hi).corner.DF.mul ≫ (σ.shoreHost O hV hp i pD pA pW pWv hi).k =
      ((σ.shoreHost O hV hp i pD pA pW pWv hi).k ⊗ₘ (σ.shoreHost O hV hp i pD pA pW pWv hi).k) ≫
        (carrierTensorIso O.res σ.D σ.D hV hp pD pD (passesCarrier_tensor O.res hV hp _ _ pD pD)).hom ≫
        carrierHom O.res hV hp (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic)
          (passesCarrier_tensor O.res hV hp _ _ pD pD) pD :=
  (σ.shoreHost O hV hp i pD pA pW pWv hi).corner_k_mul.trans
    (congrArg (fun t => ((σ.shoreHost O hV hp i pD pA pW pWv hi).k ⊗ₘ (σ.shoreHost O hV hp i pD pA pW pWv hi).k) ≫ t)
      (letterMul_eq O.res σ.D coordinateCopy_specialDaggerFrobenius hV hp
        (Carrier.hom_copy_of_carrierMagic σ.D σ.D_magic) (hom_onesCol σ.D σ.D_rowUnit) pD
        (passesCarrier_tensor O.res hV hp σ.D σ.D pD pD)))

end OddSupportPair.ShoreMatrices.Side

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (RestrictsL ReadsL₂ readsL₂_of_restrictsL
  restrictsL_tensor restrictsL_unit)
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

open scoped Notation.Pre Notation.actc Notation.rlc Notation.ExtC RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.PRC
  RNatCell.Notation.Sw Notation.PJ RNatCell.Notation.SPad Notation.XoC Notation.PX RNatCell.Notation.IMw
  RNatCell.Notation.IHw RNatCell.Notation.PMul_PUnit₀

/-! ### The product and the unit of each probe -/

/-- **The product of the probe of each shore at the cell**, on the words with the projection letters. -/
abbrev cellProbeMul : ∀ b : Bool,
    ((ExtC).side b).probe.obj ⊗ ((ExtC).side b).probe.obj ⟶ ((ExtC).side b).probe.obj
  | false => ReadWords.inlHom (B' := PRC) ((Sw) false).X.mulP
  | true => ReadWords.inlHom (B' := PRC) ((Sw) true).X.mulP

/-- **The unit of the probe of each shore at the cell**, on the words with the projection letters. -/
abbrev cellProbeUnit : ∀ b : Bool, 𝟙_ _ ⟶ ((ExtC).side b).probe.obj
  | false => ReadWords.inlHom (B' := PRC) ((Sw) false).X.unitP
  | true => ReadWords.inlHom (B' := PRC) ((Sw) true).X.unitP

/-! ### The readings at the paddings of the shores -/

private theorem readsL₂_map_eq {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
    [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {κ : PadCoordReading dw}
    {Mp Hp X Y : Cw} {Pr : PaddingPresentations κ Mp Hp X} {Pr' : PaddingPresentations κ Mp Hp Y} {φ φ' : X ⟶ Y}
    {Φ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (e : φ = φ') : ReadsL₂ Pr Pr' φ' Φ := e ▸ h

/-- **The padding of the left shore reads the product of its probe as the COPY product** of the points of the base word
of the range of the probe (Lemma 15.16). -/
theorem cellPadS_mul_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (SPad false) (SPad false)) (SPad false) ((PMul) false)
      (Coord.ofMat (X := XoC false ⊗ XoC false) (Y := XoC false) (coordinateCopy (C := (XoC false).ι))ᴴ) := by
  have h := (Pre).toShores.extPadding_mul_readsL₂ O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base)
    ((passc) (rlc (.D false)).base)
    (passesCarrier_tensor O.res hV hp _ _ ((passc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base)) (actc)
    false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
    (Carrier.hom_copy_of_carrierMagic M.leftSide.D M.leftSide.D_magic)
    (M.leftSide.cut_mul_opened O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))
  exact readsL₂_map_eq h ((Pre).toShores.inlHom_liftProbe_mulP false).symm

/-- **The padding of the mirror shore reads the product of its probe as the COPY product.** -/
theorem cellPadS_mul_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (SPad true) (SPad true)) (SPad true) ((PMul) true)
      (Coord.ofMat (X := XoC true ⊗ XoC true) (Y := XoC true) (coordinateCopy (C := (XoC true).ι))ᴴ) := by
  have h := (Pre).toShores.extPadding_mul_readsL₂ O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base)
    ((passc) (rlc (.D true)).base)
    (passesCarrier_tensor O.res hV hp _ _ ((passc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base)) (actc)
    true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
    (Carrier.hom_copy_of_carrierMagic M.rightSide.D M.rightSide.D_magic)
    (M.rightSide.cut_mul_opened O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))
  exact readsL₂_map_eq h ((Pre).toShores.inlHom_liftProbe_mulP true).symm

/-- **The padding of the left shore reads the unit of its probe as the column of ones** (Lemma 15.16: the unit of the
cut is the opened seed of the unit of the copying algebra). -/
theorem cellPadS_unit_reads_false :
    ReadsL₂ (PaddingPresentations.unit (SPad false).left_cancel (SPad false).right_cancel) (SPad false)
      ((PUnit₀) false)
      (Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := XoC false) (onesCol (XoC false).ι)) := by
  have h := (Pre).toShores.extPadding_unit_readsL₂ O.res hV hp (Fine.wordCar (Pc) (rlc (.D false)).base)
    ((passc) (rlc (.D false)).base) (actc) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)
    (M.leftSide.ones_passesLiterally O hV hp pDL)
    (M.leftSide.cut_unit_seed O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt (sort := O.sort) true r₀))
  exact readsL₂_map_eq h ((Pre).toShores.inlHom_liftProbe_unitP false).symm

/-- **The padding of the mirror shore reads the unit of its probe as the column of ones.** -/
theorem cellPadS_unit_reads_true :
    ReadsL₂ (PaddingPresentations.unit (SPad true).left_cancel (SPad true).right_cancel) (SPad true)
      ((PUnit₀) true)
      (Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Y := XoC true) (onesCol (XoC true).ι)) := by
  have h := (Pre).toShores.extPadding_unit_readsL₂ O.res hV hp (Fine.wordCar (Pc) (rlc (.D true)).base)
    ((passc) (rlc (.D true)).base) (actc) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)
    (M.rightSide.ones_passesLiterally O hV hp pDR)
    (M.rightSide.cut_unit_seed O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt (sort := O.sort) false l₀))
  exact readsL₂_map_eq h ((Pre).toShores.inlHom_liftProbe_unitP true).symm

end SymPlGH.Evaluation.Odd.Record
