module

public import SymPlGH.Paper.Section15CutsGeneratorsMatrix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadC
public import SymPlGH.Evaluation.Odd.Record.CodeAtomConj

/-!
# Lemma 15.72(iii): the padded readings of the tests are the parts of grade zero of the two-letter strings

At the cell, the test of the side `b` is the realization of the total-zero pair on the square of the probe of that
side (`cellPDDE`, `twoLetterPartHom`). Both padded presentations of the square read it as a coordinate map; that map is
the part of grade zero `P_{F_b F_b}` of the two-letter string (Lemma 15.29), on the coordinates of the string, and the
reading determines the map.

* `mat_rightUnitorConj`: a map of `X ⊗ X` read on `X ⊗ (X ⊗ 𝟙)` is the same matrix on the reindexed coordinates.
* `cellPDDXL_mat`, `cellPDDXR_mat`: **the coordinate maps read from the total-zero pairs of the two probes are the
  parts of grade zero `P_{F_L F_L}` and `P_{F_R F_R}`** (Lemmas 15.16, 15.29, 15.66).
* `cellPDDE_reads_false`, `cellPDDE_reads_true`: both presentations read the total-zero pair as that map;
  `cellPDDE_eq_of_readsL_false`, `cellPDDE_eq_of_readsL_true`: **it is the only map of the square so read**.
* `twoLetterPartHom_reads`, `twoLetterPartHom_eq_of_readsL`: the same for the projection of the test of the
  two-letter part of each side at the cell.

Paper: Lemmas 15.16, 15.17, 15.29, 15.66, 15.72(iii); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (power)
open scoped Kronecker

/-- **A map of `X ⊗ X` read on `X ⊗ (X ⊗ 𝟙)`** through the right unitor of the second factor has the same matrix on
the reindexed coordinates. -/
theorem mat_rightUnitorConj {X : SymPlGH.Evaluation.Frames.Coord} (Q : X ⊗ X ⟶ X ⊗ X) :
    SymPlGH.Evaluation.Frames.Coord.mat (rightUnitorConj Q) = (SymPlGH.Evaluation.Frames.Coord.mat Q).submatrix (Equiv.prodCongr (Equiv.refl X.ι) (Equiv.prodPUnit X.ι))
      (Equiv.prodCongr (Equiv.refl X.ι) (Equiv.prodPUnit X.ι)) := by
  ext ⟨a, b, u⟩ ⟨a', b', u'⟩
  simp only [rightUnitorConj, SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft, SymPlGH.Evaluation.Frames.Coord.mat_rightUnitor_hom,
    SymPlGH.Evaluation.Frames.Coord.mat_rightUnitor_inv, SymPlGH.Evaluation.Frames.Coord.one_kronecker_permMatrix, SymPlGH.Evaluation.Frames.Coord.permMatrix_mul, SymPlGH.Evaluation.Frames.Coord.mul_permMatrix]
  rfl

section Generic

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

open scoped Notation.Pre Notation.actc Notation.rlc Notation.ExtC RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.PRC
  Notation.PLift RNatCell.Notation.PadL RNatCell.Notation.PadR

set_option hygiene false in
local notation "eC" => cellCutE M O hV l₀ r₀

open scoped Notation.Wc_cellJ

set_option hygiene false in
local notation "DCc" => cellDualCut M O hV hp pL1 pLv l₀ r₀

open scoped Notation.LetM Notation.LetH

set_option hygiene false in
local notation "Vc" => cellPadV M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀

open scoped RNatCell.Notation.IM RNatCell.Notation.IH

set_option hygiene false in
local notation "EndC" => cellPadEnd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

open scoped Notation.PJ

set_option hygiene false in
local notation "PW" => cellPadW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.SPad Notation.XoC

set_option hygiene false in
local notation "XoC₂" => cellPadXo₂ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw


open scoped RNatCell.Notation.PE

set_option hygiene false in
local notation "SqL" => cellPDDXL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
local notation "SqR" => cellPDDXR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

/-- **The coordinate map read from the total-zero pair of the left probe is `P_{F_L F_L}`** (Lemmas 15.16, 15.29,
15.66), on the coordinates of the string `F_L F_L`. -/
theorem cellPDDXL_mat : SymPlGH.Evaluation.Frames.Coord.mat (SqL) = Paper.Section15Steps.gradeZeroProj d [(false, false), (false, false)] := by
  rw [← totalZeroPair_eq_gradeZeroProj_twoLetter d false]
  exact mat_rightUnitorConj _

/-- **The coordinate map read from the total-zero pair of the mirror probe is `P_{F_R F_R}`** (Lemmas 15.16, 15.29,
15.66): the total-zero pair of the mirror shore is the conjugate of that of the right fine strand, which is real. -/
theorem cellPDDXR_mat : SymPlGH.Evaluation.Frames.Coord.mat (SqR) = Paper.Section15Steps.gradeZeroProj d [(true, false), (true, false)] := by
  rw [← totalZeroPair_eq_gradeZeroProj_twoLetter d true, ← d.totalZeroPair_map_star true]
  exact mat_rightUnitorConj _

/-- **Both padded presentations read the total-zero pair of the left probe as `P_{F_L F_L}`.** -/
theorem cellPDDE_reads_false :
    (power ((ExtC).side false) (PJ false) 2).ReadsL ((PE) false) (SqL) ∧
      (power ((ExtC).side false) (PJ false) 2).ReadsR ((PE) false) (SqL) := by
  have h := cellPDD_joint_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  rwa [cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    false] at h

/-- **Both padded presentations read the total-zero pair of the mirror probe as `P_{F_R F_R}`.** -/
theorem cellPDDE_reads_true :
    (power ((ExtC).side true) (PJ true) 2).ReadsL ((PE) true) (SqR) ∧
      (power ((ExtC).side true) (PJ true) 2).ReadsR ((PE) true) (SqR) := by
  have h := cellPDD_joint_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  rwa [cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    true] at h

/-- **The total-zero pair of the left probe is the only map of the square read as `P_{F_L F_L}`** (Lemma 15.16: the
reading is faithful). -/
theorem cellPDDE_eq_of_readsL_false {φ : ((ExtC).side false).power 2 ⟶ ((ExtC).side false).power 2}
    (h : (power ((ExtC).side false) (PJ false) 2).ReadsL φ (SqL)) : φ = (PE) false :=
  PaddingPresentations.eq_of_readsL h
    (cellPDDE_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).1

/-- **The total-zero pair of the mirror probe is the only map of the square read as `P_{F_R F_R}`.** -/
theorem cellPDDE_eq_of_readsL_true {φ : ((ExtC).side true).power 2 ⟶ ((ExtC).side true).power 2}
    (h : (power ((ExtC).side true) (PJ true) 2).ReadsL φ (SqR)) : φ = (PE) true :=
  PaddingPresentations.eq_of_readsL h
    (cellPDDE_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw).1

end Generic

/-! ### The tests of the two-letter parts at the cell -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option hygiene false in
local notation "ExtY" => cellExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PJY" => cellPadJ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "SqLY" => cellPDDXL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "SqRY" => cellPDDXR Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- **The test of the two-letter part of the left side is read as `P_{F_L F_L}`** (Lemmas 15.16, 15.29;
step 15.p.9.cuts): both padded presentations of the square of the probe read the projection of the test as the
coordinate map whose matrix is the part of grade zero of the two-letter string. -/
theorem twoLetterPartHom_reads_false :
    (power ((ExtY).side false) (PJY false) 2).ReadsL (Y.twoLetterPartHom false).hom (SqLY) ∧
      (power ((ExtY).side false) (PJY false) 2).ReadsR (Y.twoLetterPartHom false).hom (SqLY) ∧
      SymPlGH.Evaluation.Frames.Coord.mat (SqLY) =
        Paper.Section15Steps.gradeZeroProj Y.d [(false, false), (false, false)] :=
  ⟨(cellPDDE_reads_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).1,
    (cellPDDE_reads_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).2,
    cellPDDXL_mat Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw⟩

/-- **The test of the two-letter part of the right side is read as `P_{F_R F_R}`.** -/
theorem twoLetterPartHom_reads_true :
    (power ((ExtY).side true) (PJY true) 2).ReadsL (Y.twoLetterPartHom true).hom (SqRY) ∧
      (power ((ExtY).side true) (PJY true) 2).ReadsR (Y.twoLetterPartHom true).hom (SqRY) ∧
      SymPlGH.Evaluation.Frames.Coord.mat (SqRY) =
        Paper.Section15Steps.gradeZeroProj Y.d [(true, false), (true, false)] :=
  ⟨(cellPDDE_reads_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).1,
    (cellPDDE_reads_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).2,
    cellPDDXR_mat Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw⟩

/-- **The test of the two-letter part of the left side is the only map of the square read as `P_{F_L F_L}`.** -/
theorem twoLetterPartHom_eq_of_readsL_false {φ : Y.twoLetterWord false ⟶ Y.twoLetterWord false}
    (h : (power ((ExtY).side false) (PJY false) 2).ReadsL φ.hom (SqLY)) : φ = Y.twoLetterPartHom false :=
  InducedCategory.hom_ext (cellPDDE_eq_of_readsL_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h)

/-- **The test of the two-letter part of the right side is the only map of the square read as `P_{F_R F_R}`.** -/
theorem twoLetterPartHom_eq_of_readsL_true {φ : Y.twoLetterWord true ⟶ Y.twoLetterWord true}
    (h : (power ((ExtY).side true) (PJY true) 2).ReadsL φ.hom (SqRY)) : φ = Y.twoLetterPartHom true :=
  InducedCategory.hom_ext (cellPDDE_eq_of_readsL_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
