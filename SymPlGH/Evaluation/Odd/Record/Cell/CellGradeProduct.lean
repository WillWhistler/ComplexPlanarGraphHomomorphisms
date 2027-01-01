module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLift
public import SymPlGH.Evaluation.Odd.Record.PadIsoRangeLaws
public import SymPlGH.Evaluation.Odd.Fine.CodeDataAtoms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The grade code of each probe at the cell and its laws (Lemmas 15.16 and 15.17)

Lemma 15.17 (the bundle of a lifted maximal code is an even braided-commutative special
dagger Frobenius algebra; equations between lifted maps hold when they hold at the matching cut), Lemma 15.16 (the
free presentations of the probe read the maps of the words of probes), Lemma 15.16 (the code of the maximal anchored
expectation is spanned by its atoms).

On the square `P ⊗ P` of the probe of each shore at the cell, on the words with the projection letters:

* `cellGradeCap`, `cellGradeCup`: the cap `m η^*` and the cup `η m^*` of the probe;
* `cellGradeComp`: the product of the pair algebra `P ⊗ P`, contracting the middle letters by the cap;
* `cellGradeE`: the code projection of the probe on `P ⊗ P`; `cellGradeMul := (e ⊗ e) comp e`;
* `cellGradeCap_reads_false`, …, `cellGradeE_reads_true`: **the padding of the shore reads them as the COPY cap, the
  COPY cup, the composition of matrices and the code projection** `Q` of the points of the base word of the range of
  the probe (`readsL₂_cap`, `readsL₂_cup`, `readsL₂_pairMul`, `readsL₂_rightUnitor_conj`);
* `cellGradeAtoms`: the uniform atoms of `Q`, the code atoms of the maximal code of the strand and their conjugates;
* `cellGrade_e_idem`, `cellGrade_e_adj`, `cellGrade_mul_proj`,
  `cellGrade_tensor_mul`, `cellGrade_unit_proj`, `cellGrade_mul_assoc`, `cellGrade_unit_mul`, `cellGrade_mul_unit`,
  `cellGrade_special` (with the scalar `cellGradeScalar = 1/r`) and `cellGrade_frobenius`: **`e`, `mu` and the cup
  satisfy the laws of a special dagger Frobenius algebra on the range of `e`**, cut by `e` on the passive legs: the
  readings carry the laws of the COPY algebra of the atoms onto the range of their columns
  (`PaddingPresentations.isoRangeReads_*`).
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
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (ReadsL₂)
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

open scoped Notation.Pre Notation.actc Notation.ExtC RNatCell.Notation.SPad Notation.XoC RNatCell.Notation.PMul_PUnit₀
  Notation.DagW Notation.WdC Notation.Pb

/-! ### The cap, the cup and the pair product of each probe -/

/-- **The cap of the probe of each shore at the cell**: `m η^*`. -/
abbrev cellGradeCap (b : Bool) : Pb ⊗ Pb ⟶ 𝟙_ _ :=
  (PMul) b ≫ (DagW) ((PUnit₀) b)

/-- **The cup of the probe of each shore at the cell**: `η m^*`. -/
abbrev cellGradeCup (b : Bool) : 𝟙_ _ ⟶ Pb ⊗ Pb :=
  (PUnit₀) b ≫ (DagW) ((PMul) b)

/-- **The product of the pair algebra of the probe of each shore**, contracting the middle letters by the cap. -/
abbrev cellGradeComp (b : Bool) : (Pb ⊗ Pb) ⊗ (Pb ⊗ Pb) ⟶ Pb ⊗ Pb :=
  Record.NestedPair.pairMul _ _
    (cellGradeCap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b)

open scoped RNatCell.Notation.GCap

set_option hygiene false in
local notation "GCup" => cellGradeCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

open scoped RNatCell.Notation.GComp

set_option hygiene false in
local notation "Smul" => cellPadS_mul_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
local notation "Sunit" => cellPadS_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
local notation "SmulR" => cellPadS_mul_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.SunitR

/-- **The padding of the left shore reads the cap of its probe as the COPY cap.** -/
theorem cellGradeCap_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (SPad false) (SPad false))
      (PaddingPresentations.unit (SPad false).left_cancel (SPad false).right_cancel) ((GCap) false)
      (coordCopyCap (XoC false).ι) :=
  PaddingPresentations.readsL₂_coord_congr (PaddingPresentations.readsL₂_cap (SPad false) (SPad false).left_cancel
    (SPad false).right_cancel (Smul) (Sunit)) (coordCopyCap_eq_ofMat (I := (XoC false).ι))

/-- **The padding of the mirror shore reads the cap of its probe as the COPY cap.** -/
theorem cellGradeCap_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (SPad true) (SPad true))
      (PaddingPresentations.unit (SPad true).left_cancel (SPad true).right_cancel) ((GCap) true)
      (coordCopyCap (XoC true).ι) :=
  PaddingPresentations.readsL₂_coord_congr (PaddingPresentations.readsL₂_cap (SPad true) (SPad true).left_cancel
    (SPad true).right_cancel (SmulR) (SunitR)) (coordCopyCap_eq_ofMat (I := (XoC true).ι))

/-- **The padding of the left shore reads the cup of its probe as the COPY cup.** -/
theorem cellGradeCup_reads_false :
    ReadsL₂ (PaddingPresentations.unit (SPad false).left_cancel (SPad false).right_cancel)
      (PaddingPresentations.tensor (SPad false) (SPad false)) ((GCup) false) (coordCopyCup (XoC false).ι) :=
  PaddingPresentations.readsL₂_coord_congr (PaddingPresentations.readsL₂_cup (SPad false) (SPad false).left_cancel
    (SPad false).right_cancel (Smul) (Sunit)) (coordCopyCup_eq_ofMat (I := (XoC false).ι))

/-- **The padding of the mirror shore reads the cup of its probe as the COPY cup.** -/
theorem cellGradeCup_reads_true :
    ReadsL₂ (PaddingPresentations.unit (SPad true).left_cancel (SPad true).right_cancel)
      (PaddingPresentations.tensor (SPad true) (SPad true)) ((GCup) true) (coordCopyCup (XoC true).ι) :=
  PaddingPresentations.readsL₂_coord_congr (PaddingPresentations.readsL₂_cup (SPad true) (SPad true).left_cancel
    (SPad true).right_cancel (SmulR) (SunitR)) (coordCopyCup_eq_ofMat (I := (XoC true).ι))

/-- **The padding of the left shore reads the pair product of its probe as the composition of matrices** (the pair
product of the COPY algebra of the coordinates). -/
theorem cellGradeComp_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (PaddingPresentations.tensor (SPad false) (SPad false))
        (PaddingPresentations.tensor (SPad false) (SPad false))) (PaddingPresentations.tensor (SPad false) (SPad false))
      ((GComp) false)
      (Record.NestedPair.pairMul (Coord.of (XoC false).ι) (Coord.of (XoC false).ι) (coordCopyCap (XoC false).ι)) :=
  PaddingPresentations.readsL₂_pairMul (SPad false) (SPad false).left_cancel (SPad false).right_cancel
    (cellGradeCap_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The padding of the mirror shore reads the pair product of its probe as the composition of matrices.** -/
theorem cellGradeComp_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (PaddingPresentations.tensor (SPad true) (SPad true))
        (PaddingPresentations.tensor (SPad true) (SPad true))) (PaddingPresentations.tensor (SPad true) (SPad true))
      ((GComp) true)
      (Record.NestedPair.pairMul (Coord.of (XoC true).ι) (Coord.of (XoC true).ι) (coordCopyCap (XoC true).ι)) :=
  PaddingPresentations.readsL₂_pairMul (SPad true) (SPad true).left_cancel (SPad true).right_cancel
    (cellGradeCap_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-! ### The code projection on the square of each probe -/

variable (d : FineCodeData M.X S.charts.right S.charts.left)

open scoped RNatCell.Notation.CE

/-- **The code projection of each probe on `P ⊗ P`**: the code projection on `P ⊗ (P ⊗ 1)` conjugated by the right
unitor. -/
abbrev cellGradeE (b : Bool) : Pb ⊗ Pb ⟶ Pb ⊗ Pb :=
  (Pb ◁ (ρ_ Pb).inv) ≫ (CE) b ≫ (Pb ◁ (ρ_ Pb).hom)

/-- **The matrix of the code projection of each probe** in the coordinates of its square. -/
abbrev cellGradeQ : ∀ b : Bool, Matrix ((XoC b).ι × (XoC b).ι) ((XoC b).ι × (XoC b).ι) ℂ
  | false => (d.D false).commutantChannel
  | true => (d.D true).commutantChannel.map star

open scoped RNatCell.Notation.GE

/-- **The product of the grade code of each probe**: `(e ⊗ e) comp e`. -/
abbrev cellGradeMul (b : Bool) : (Pb ⊗ Pb) ⊗ (Pb ⊗ Pb) ⟶ Pb ⊗ Pb :=
  ((GE) b ⊗ₘ (GE) b) ≫ (GComp) b ≫ (GE) b

private theorem rightUnitorConj_cancel {X : SymPlGH.Evaluation.Frames.Coord} (Q : X ⊗ X ⟶ X ⊗ X) :
    (X ◁ (ρ_ X).inv) ≫ rightUnitorConj Q ≫ (X ◁ (ρ_ X).hom) = Q := by
  simp only [rightUnitorConj, Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc,
    MonoidalCategory.whiskerLeft_inv_hom, Category.comp_id]

/-- **The padding of the left shore reads the code projection of its probe on `P ⊗ P` as `Q`.** -/
theorem cellGradeE_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (SPad false) (SPad false))
      (PaddingPresentations.tensor (SPad false) (SPad false)) ((GE) false)
      (Coord.ofMat (X := Coord.of (XoC false).ι ⊗ Coord.of (XoC false).ι)
        (Y := Coord.of (XoC false).ι ⊗ Coord.of (XoC false).ι) (cellGradeQ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d false)) := by
  have h₀ := (cellCodeProj_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).1
  have h₁ := PaddingPresentations.readsL₂_rightUnitor_conj (SPad false) (SPad false).left_cancel
    (SPad false).right_cancel ((PaddingPresentations.readsL₂_self_iff _ _ _).2 h₀)
  exact PaddingPresentations.readsL₂_coord_congr h₁ (rightUnitorConj_cancel _)

/-- **The padding of the mirror shore reads the code projection of its probe on `P ⊗ P` as `Q`.** -/
theorem cellGradeE_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (SPad true) (SPad true))
      (PaddingPresentations.tensor (SPad true) (SPad true)) ((GE) true)
      (Coord.ofMat (X := Coord.of (XoC true).ι ⊗ Coord.of (XoC true).ι)
        (Y := Coord.of (XoC true).ι ⊗ Coord.of (XoC true).ι) (cellGradeQ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d true)) := by
  have h₀ := (cellCodeProj_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).1
  have h₁ := PaddingPresentations.readsL₂_rightUnitor_conj (SPad true) (SPad true).left_cancel
    (SPad true).right_cancel ((PaddingPresentations.readsL₂_self_iff _ _ _).2 h₀)
  exact PaddingPresentations.readsL₂_coord_congr h₁ (rightUnitorConj_cancel _)

/-! ### The laws of the grade code, for uniform atoms of the code projection -/

/-- **The uniform atoms of the code projection of each probe**: the code atoms of the maximal code of its strand, and
their conjugates on the mirror strand (Lemma 15.16; `FineCodeData.uniformAtoms`, `FineCodeData.starUniformAtoms`). -/
def cellGradeAtoms : ∀ b, UniformAtoms (XoC b).ι
    (cellGradeQ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
  | false => (d.uniformAtoms false).reinst _ _
  | true => (d.starUniformAtoms true).reinst _ _

open scoped RNatCell.Notation.At

/-- **The scalar of the special law of the grade code of each probe**: `c̄ c = 1/r`, `c = r^{-1/2}`. -/
abbrev cellGradeScalar (b : Bool) : ℂ :=
  starRingEnd ℂ ((Real.sqrt (At b).r : ℝ) : ℂ)⁻¹ * ((Real.sqrt (At b).r : ℝ) : ℂ)⁻¹

open scoped RNatCell.Notation.GMul

set_option hygiene false in
local notation "EF" => cellGradeE_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw d

set_option hygiene false in
local notation "ET" => cellGradeE_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw d

/-- **The padding of the left shore reads the code projection as the range projection of the atom columns.** -/
theorem cellGradeE_iso_reads_false :
    ReadsL₂ (PaddingPresentations.tensor (SPad false) (SPad false))
      (PaddingPresentations.tensor (SPad false) (SPad false)) ((GE) false)
      (FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger (At false).iso) :=
  PaddingPresentations.readsL₂_coord_congr (EF) (At false).ofMat_eq

/-- **The padding of the mirror shore reads the code projection as the range projection of the atom columns.** -/
theorem cellGradeE_iso_reads_true :
    ReadsL₂ (PaddingPresentations.tensor (SPad true) (SPad true))
      (PaddingPresentations.tensor (SPad true) (SPad true)) ((GE) true)
      (FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger (At true).iso) :=
  PaddingPresentations.readsL₂_coord_congr (ET) (At true).ofMat_eq

open scoped RNatCell.Notation.IF_IT_etc RNatCell.Notation.UF_UT

/-- **The code projection of each probe is idempotent.** -/
theorem cellGrade_e_idem : ∀ b, (GE) b ≫ (GE) b = (GE) b
  | false => PaddingPresentations.isoRangeReads_e_idem (A := Coord.copyAlgebra (At false).G) _ (At false).iso_iso (IF)
  | true => PaddingPresentations.isoRangeReads_e_idem (A := Coord.copyAlgebra (At true).G) _ (At true).iso_iso (IT)

/-- **The code projection of each probe is self-adjoint.** -/
theorem cellGrade_e_adj : ∀ b, (DagW) ((GE) b) = (GE) b
  | false => PaddingPresentations.isoRangeReads_e_adj (A := Coord.copyAlgebra (At false).G) _ (IF)
  | true => PaddingPresentations.isoRangeReads_e_adj (A := Coord.copyAlgebra (At true).G) _ (IT)

/-- **The product of the grade code lands in the range of the code projection.** -/
theorem cellGrade_mul_proj : ∀ b, (GMul) b ≫ (GE) b = (GMul) b
  | false => PaddingPresentations.isoRangeReads_mul_proj (A := Coord.copyAlgebra (At false).G) _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF)
  | true => PaddingPresentations.isoRangeReads_mul_proj (A := Coord.copyAlgebra (At true).G) _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT)

/-- **The product of the grade code sees only the range of the code projection.** -/
theorem cellGrade_tensor_mul : ∀ b, ((GE) b ⊗ₘ (GE) b) ≫ (GMul) b = (GMul) b
  | false => PaddingPresentations.isoRangeReads_tensor_mul (A := Coord.copyAlgebra (At false).G) _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF)
  | true => PaddingPresentations.isoRangeReads_tensor_mul (A := Coord.copyAlgebra (At true).G) _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT)

/-- **The product of the grade code is associative on the range of the code projection.** -/
theorem cellGrade_mul_assoc : ∀ b, ((GMul) b ⊗ₘ (GE) b) ≫ (GMul) b =
    (α_ (Pb ⊗ Pb) (Pb ⊗ Pb) (Pb ⊗ Pb)).hom ≫ ((GE) b ⊗ₘ (GMul) b) ≫ (GMul) b
  | false => PaddingPresentations.isoRangeReads_assoc (A := Coord.copyAlgebra (At false).G) _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF)
  | true => PaddingPresentations.isoRangeReads_assoc (A := Coord.copyAlgebra (At true).G) _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT)

/-- **The product of the grade code is special**, with the scalar `1/r`. -/
theorem cellGrade_special : ∀ b, (DagW) ((GMul) b) ≫ (GMul) b = cellGradeScalar M xfer O hV hp pDL pAR pL1 pLv pAL pR1
    pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b • (GE) b
  | false => PaddingPresentations.isoRangeReads_special (A := Coord.copyAlgebra (At false).G) _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF)
  | true => PaddingPresentations.isoRangeReads_special (A := Coord.copyAlgebra (At true).G) _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT)

/-- **The product of the grade code satisfies the Frobenius law** on the range of the code projection. -/
theorem cellGrade_frobenius : ∀ b, ((GE) b ⊗ₘ (DagW) ((GMul) b)) ≫ (α_ (Pb ⊗ Pb) (Pb ⊗ Pb) (Pb ⊗ Pb)).inv ≫
    ((GMul) b ⊗ₘ (GE) b) = (GMul) b ≫ (DagW) ((GMul) b)
  | false => PaddingPresentations.isoRangeReads_frobenius (A := Coord.copyAlgebra (At false).G) _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF)
  | true => PaddingPresentations.isoRangeReads_frobenius (A := Coord.copyAlgebra (At true).G) _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT)

/-- **The cup of each probe lies in the range of the code projection.** -/
theorem cellGrade_unit_proj : ∀ b, (GCup) b ≫ (GE) b = (GCup) b
  | false => PaddingPresentations.isoRangeReads_unit_proj (A := Coord.copyAlgebra (At false).G) _ _ _
      (At false).iso_iso (At false).pairMul_iso (IF) (At false).cup_eq (UF)
  | true => PaddingPresentations.isoRangeReads_unit_proj (A := Coord.copyAlgebra (At true).G) _ _ _
      (At true).iso_iso (At true).pairMul_iso (IT) (At true).cup_eq (UT)

/-- **The cup of each probe is a left unit of the grade code** on the range of the code projection. -/
theorem cellGrade_unit_mul : ∀ b, (λ_ (Pb ⊗ Pb)).inv ≫ ((GCup) b ⊗ₘ (GE) b) ≫ (GMul) b = (GE) b
  | false => PaddingPresentations.isoRangeReads_unit_mul (A := Coord.copyAlgebra (At false).G) _ _ _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF) (At false).cup_eq (UF) (atomScalar_mul (At false).pos)
  | true => PaddingPresentations.isoRangeReads_unit_mul (A := Coord.copyAlgebra (At true).G) _ _ _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT) (At true).cup_eq (UT) (atomScalar_mul (At true).pos)

/-- **The cup of each probe is a right unit of the grade code** on the range of the code projection. -/
theorem cellGrade_mul_unit : ∀ b, (ρ_ (Pb ⊗ Pb)).inv ≫ ((GE) b ⊗ₘ (GCup) b) ≫ (GMul) b = (GE) b
  | false => PaddingPresentations.isoRangeReads_mul_unit (A := Coord.copyAlgebra (At false).G) _ _ _
      (At false).iso_iso (At false).pairMul_iso (IF) (CF) (At false).cup_eq (UF) (atomScalar_mul (At false).pos)
  | true => PaddingPresentations.isoRangeReads_mul_unit (A := Coord.copyAlgebra (At true).G) _ _ _
      (At true).iso_iso (At true).pairMul_iso (IT) (CT) (At true).cup_eq (UT) (atomScalar_mul (At true).pos)

end SymPlGH.Evaluation.Odd.Record
