module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCarrier
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostReads
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJJoin
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerMixedCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerNative
public import SymPlGH.Evaluation.Odd.Record.FineCutTwin
public import SymPlGH.Evaluation.Odd.Record.CodeAtomConj
public import SymPlGH.Evaluation.Odd.Fine.CoordPairJoin
public import SymPlGH.Evaluation.Odd.Fine.ExchangeAgreeMixed
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the two total-zero lifts through the host at the cell, read and joined to the fine carriers
(Section 15)

Section 15 (two actual eligible passages agree on every full total-zero word of the
probe), Section 15 (on matching corners the neutral crossing through a fine probe is the native one; for the mixed
pair use the realised passage), Lemma 15.17 (the passage of `X_t ⊗ X_f` through the host),
Lemma 15.16 (the host twist `τ`, read from the plane four-cycle).

* `Fine.ofMat_squarePadMat`, `Fine.ofMat_unsquarePadMat`: a matrix on the square reindexed to the word
  `X ⊗ (X ⊗ 𝟙)` is the matrix conjugated by the right unitor;
* `Fine.ofMat_cornerPairMat`: the cut `(1 ⊗ Q) c_g (Q ⊗ 1)` of the cable of a passage over a pair is the passage of the
  pair compressed by `Q`;
* `cellMixMat_false_eq`, `cellMixMat_true_eq`: the realised mixed passages are the double fine compression of the
  four-cycle and its reverse;
* `cellJPassT`: the four readings of the passages of a lift through a probe, cabled over the probes and composed over
  the lifts;
* `cellJPassT_reads`: **the passage of `X_t ⊗ X_f` through the host is read as `cellJPassT`** (hypothesis `hT` of the
  laws of the comparison code at the cell);
* `cellJPassT_coord`: **the compression of `cellJPassT` to the host letters is the host cable compressed to the
  total-zero range** of any fine cut of the conjugate-mirror datum (hypothesis `hTc`): the own passages are the native
  self-passages (Section 15), the realised mixed passages agree with `τ` and `R_0 = τ^*` on the total-zero pairs
  (Section 15), and the twist carries the host cable to the passage of the two pairs (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Chains (padPair)
open scoped Kronecker

/-- A matrix on `Y × (X × X)` reindexed to `Y × (X × (X × 𝟙))`. -/
abbrev squarePadMat (Xo Yo : Coord) (A : Matrix (Yo.ι × (Xo.ι × Xo.ι)) ((Xo.ι × Xo.ι) × Yo.ι) ℂ) :
    Matrix (Yo.ι × (Xo.ι × (Xo.ι × PUnit))) ((Xo.ι × (Xo.ι × PUnit)) × Yo.ι) ℂ :=
  Coord.permMatrix (Equiv.prodCongr (Equiv.refl Yo.ι) (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)) *
    A * Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl Xo.ι) (Equiv.prodPUnit Xo.ι).symm)
      (Equiv.refl Yo.ι)).symm

/-- **A matrix on the square reindexed to the word `X ⊗ (X ⊗ 𝟙)`** is the map conjugated by the right unitor. -/
theorem ofMat_squarePadMat (Xo Yo : Coord) (A : Matrix (Yo.ι × (Xo.ι × Xo.ι)) ((Xo.ι × Xo.ι) × Yo.ι) ℂ) :
    Coord.ofMat (X := (Xo ⊗ (Xo ⊗ 𝟙_ Coord)) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ (Xo ⊗ 𝟙_ Coord))) (squarePadMat Xo Yo A) =
      ((Xo ◁ (ρ_ Xo).hom) ▷ Yo) ≫ Coord.ofMat (X := (Xo ⊗ Xo) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ Xo)) A ≫
        (Yo ◁ (Xo ◁ (ρ_ Xo).inv)) := by
  ext1
  simp only [squarePadMat, Coord.mat_comp, Coord.mat_ofMat, Coord.mat_whiskerRight, Coord.mat_whiskerLeft,
    Coord.mat_rightUnitor_hom, Coord.mat_rightUnitor_inv, Coord.one_kronecker_permMatrix,
    Coord.permMatrix_kronecker_one, Matrix.mul_assoc, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm]

/-- The unit-free form of a matrix reindexed to the word `X ⊗ (X ⊗ 𝟙)`. -/
theorem ofMat_unsquarePadMat (Xo Yo : Coord) (A : Matrix (Yo.ι × (Xo.ι × Xo.ι)) ((Xo.ι × Xo.ι) × Yo.ι) ℂ) :
    ((Xo ◁ (ρ_ Xo).inv) ▷ Yo) ≫
        Coord.ofMat (X := (Xo ⊗ (Xo ⊗ 𝟙_ Coord)) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ (Xo ⊗ 𝟙_ Coord))) (squarePadMat Xo Yo A) ≫
        (Yo ◁ (Xo ◁ (ρ_ Xo).hom)) = Coord.ofMat (X := (Xo ⊗ Xo) ⊗ Yo) (Y := Yo ⊗ (Xo ⊗ Xo)) A := by
  rw [ofMat_squarePadMat]
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id]

/-- **The cut of the cable of a passage over a pair is the passage of the pair compressed on both sides.** -/
theorem ofMat_cornerPairMat (X Y : Coord) (g : Matrix (Y.ι × X.ι) (X.ι × Y.ι) ℂ)
    (Q : Matrix (X.ι × X.ι) (X.ι × X.ι) ℂ) :
    Coord.ofMat (X := (X ⊗ X) ⊗ Y) (Y := Y ⊗ (X ⊗ X)) (cornerPairMat g Q) =
      (Coord.ofMat (X := X ⊗ X) (Y := X ⊗ X) Q ▷ Y) ≫
        padPair (Coord.ofMat (X := X ⊗ Y) (Y := Y ⊗ X) g) (Coord.ofMat (X := X ⊗ Y) (Y := Y ⊗ X) g) ≫
        (Y ◁ Coord.ofMat (X := X ⊗ X) (Y := X ⊗ X) Q) := by
  ext1
  simp only [padPair, cornerPairMat, pairCableMat, Coord.mat_comp, Coord.mat_ofMat, Coord.mat_whiskerRight,
    Coord.mat_whiskerLeft, Coord.mat_associator_hom, Coord.mat_associator_inv, permMatrix_prodAssoc,
    permMatrix_prodAssoc_symm, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

local notation "χ" => starRingEnd ℂ

/-- **The realised passage of the left lift through the mirror probe is the double fine compression of the
four-cycle** (Lemma 15.16). -/
theorem cellMixMat_false_eq {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts) :
    cellMixMatFalse M = doubleFineFourCycle S.charts.right S.charts.left := by
  have hsl := fourCycleS_slide S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm M.hadamard
  have iD : (fineIncidence S.charts.left)ᴴ * fineIncidence S.charts.left = 1 := fineIncidence_isometry _
  rw [cellMixMatFalse, hsl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iD, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The realised passage of the mirror lift through the left probe is the conjugate of the reverse compression.** -/
theorem cellMixMat_true_eq {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts) :
    cellMixMatTrue M = (secondProbeExchange (doubleFineFourCycle S.charts.right S.charts.left)).map star := by
  have hsl := transitS_slide S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm M.hadamard
  have iC : (fineIncidence S.charts.right)ᴴ * fineIncidence S.charts.right = 1 := fineIncidence_isometry _
  rw [cellMixMatTrue, hsl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iC, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul]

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


open scoped Notation.Shc Notation.actc Notation.ExtC Notation.PJ Notation.UF Notation.UT Notation.Φτ Notation.Φi
  Notation.QCn Notation.LPt Notation.LPf Notation.LPn Notation.AC Notation.IncD Notation.adjC

/-- The matrix of the reading of the passage of the total-zero lift of the left probe through the left probe. -/
abbrev cellJTFf := squarePadMat (PJ false).Xo (PJ false).Xo (cornerPairMat (d.exch false false) (M.leftPDD d).P)

/-- The matrix of the reading of the passage of the total-zero lift of the left probe through the mirror probe. -/
abbrev cellJTFt := squarePadMat (PJ false).Xo (PJ true).Xo (cornerPairMat (cellMixMatFalse M) (M.leftPDD d).P)

/-- The matrix of the reading of the passage of the total-zero lift of the mirror probe through the left probe. -/
abbrev cellJTTf := squarePadMat (PJ true).Xo (PJ false).Xo (cornerPairMat (cellMixMatTrue M) (M.rightPDD d).P)

/-- The matrix of the reading of the passage of the total-zero lift of the mirror probe through the mirror probe. -/
abbrev cellJTTt :=
  squarePadMat (PJ true).Xo (PJ true).Xo (cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P)

set_option hygiene false in
local notation "JTtt" => cellJTTt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw
set_option hygiene false in
local notation "JTtf" => cellJTTf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw
set_option hygiene false in
local notation "JTft" => cellJTFt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw
set_option hygiene false in
local notation "JTff" => cellJTFf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
local notation "RJ" U:max c:max Tm:max => (U ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _)
  (Y := _ ⊗ _) Tm ≫ ((PJ c).Xo ◁ adjC U)

/-- **The reading of the passage of `X_t ⊗ X_f` through the host**: the readings of the four passages of a lift
through a probe, cabled over the two probes and composed over the two lifts. -/
def cellJPassT : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo :=
  (α_ (LPt).Xo (LPf).Xo (QCn).Xo).hom ≫
    ((LPt).Xo ◁ ((α_ (LPf).Xo (PJ true).Xo (PJ false).Xo).inv ≫
      ((RJ (UF) true (JTft)) ▷ (PJ false).Xo) ≫
      (α_ (PJ true).Xo (LPf).Xo (PJ false).Xo).hom ≫
      ((PJ true).Xo ◁ (RJ (UF) false (JTff))) ≫
      (α_ (PJ true).Xo (PJ false).Xo (LPf).Xo).inv)) ≫
    (α_ (LPt).Xo (QCn).Xo (LPf).Xo).inv ≫
    (((α_ (LPt).Xo (PJ true).Xo (PJ false).Xo).inv ≫
      ((RJ (UT) true (JTtt)) ▷ (PJ false).Xo) ≫
      (α_ (PJ true).Xo (LPt).Xo (PJ false).Xo).hom ≫
      ((PJ true).Xo ◁ (RJ (UT) false (JTtf))) ≫
      (α_ (PJ true).Xo (PJ false).Xo (LPt).Xo).inv) ▷ (LPf).Xo) ≫
    (α_ (QCn).Xo (LPt).Xo (LPf).Xo).hom

include h_vv lxfer hVe hpe hVz in
/-- **The passage of `X_t ⊗ X_f` through the host is read as `cellJPassT`** (Section 15): each passage
of a lift through a probe is read from its corner value, the own ones as the cut native self-passages, the mixed ones as
the cut realised compressions of the four-cycle. -/
theorem cellJPassT_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (LPn))
      (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer).map
      (cellJPassT M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have ha := cellIncD_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
    hpe hVz
  have hab := cellIncD_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
    hpe hVz
  have hff := cellJLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab false
    (cellLiftCut_readsMix_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD)
      (cellTNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftCut_hgNat_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  have hft := cellJLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab true
    (cellLiftCut_readsMix_false_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD) _
      (cellLiftCut_hg_false_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  have htf := cellJLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab false
    (cellLiftCut_readsMix_true_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD) _
      (cellLiftCut_hg_true_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  have htt := cellJLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer (AC) (IncD) ha hab true
    (cellLiftCut_readsMix_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD)
      (cellTNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftCut_hgNat_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  exact cellJPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer htt htf hft hff

set_option hygiene false in
local notation "Qo" => (PJ true).Xo
set_option hygiene false in
local notation "Po" => (PJ false).Xo
set_option hygiene false in
local notation "PtC" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := Qo ⊗ Qo) (Y := Qo ⊗ Qo) (d.totalZeroPair true)
set_option hygiene false in
local notation "PfC" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := Po ⊗ Po) (Y := Po ⊗ Po) (d.totalZeroPair false)
set_option hygiene false in
local notation "EC" x:max c:max => SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ x).Xo ⊗ (PJ c).Xo)
  (Y := (PJ c).Xo ⊗ (PJ x).Xo) (d.conjMirror.exch x c)

/-- The coordinate isometry of the mirror lift has range projection `P_DD` of `D_R` (`P̄_DD = P_DD`). -/
theorem cellJ_hut :
    adjC (UT) ≫ (UT) = (Qo ◁ (ρ_ Qo).hom) ≫ (PtC) ≫ (Qo ◁ (ρ_ Qo).inv) :=
  (cellLiftU_true_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw).trans (congrArg (fun A => (Qo ◁ (ρ_ Qo).hom) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := Qo ⊗ Qo)
      (Y := Qo ⊗ Qo) A ≫ (Qo ◁ (ρ_ Qo).inv)) (d.totalZeroPair_map_star true))

/-- The cut native mirror self-passage is the cut self-passage of the conjugate-mirror datum. -/
theorem cellJ_ett :
    cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P =
    cornerPairMat (d.conjMirror.exch true true) (d.totalZeroPair true) := by
  change cornerPairMat _ ((d.totalZeroPair true).map star) = _
  rw [d.totalZeroPair_map_star]
  rfl

/-- **The realised passage of the left lift through the mirror probe has the cut of `τ`** (Section 15). -/
theorem cellJ_eft :
    cornerPairMat (cellMixMatFalse M) (M.leftPDD d).P =
    cornerPairMat (d.conjMirror.exch false true) (d.totalZeroPair false) := by
  rw [cellMixMat_false_eq]
  exact d.doubleFineFourCycle_pairAgree

/-- **The realised passage of the mirror lift through the left probe has the cut of `R_0 = τ^*`** (Section 15). -/
theorem cellJ_etf :
    cornerPairMat (cellMixMatTrue M) (M.rightPDD d).P =
    cornerPairMat (d.conjMirror.exch true false) (d.totalZeroPair true) := by
  rw [cellMixMat_true_eq]
  change cornerPairMat _ ((d.totalZeroPair true).map star) = _
  rw [d.totalZeroPair_map_star]
  exact d.mixedReverse_pairAgree

/-- The unit-free reading of the mirror lift through the mirror probe is the compressed pair passage. -/
theorem cellJ_htt :
    ((Qo ◁ (ρ_ Qo).inv) ▷ Qo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _)
    (JTtt) ≫
    (Qo ◁ (Qo ◁ (ρ_ Qo).hom)) =
    ((PtC) ▷ Qo) ≫ padPair (EC true true) (EC true true) ≫ (Qo ◁ (PtC)) :=
  (ofMat_unsquarePadMat Qo Qo _).trans ((congrArg (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (Qo ⊗ Qo) ⊗ Qo)
    (Y := Qo ⊗ (Qo ⊗ Qo))) (cellJ_ett M d)).trans (ofMat_cornerPairMat Qo Qo _ _))

/-- The unit-free reading of the mirror lift through the left probe is the compressed pair passage. -/
theorem cellJ_htf :
    ((Qo ◁ (ρ_ Qo).inv) ▷ Po) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _)
    (JTtf) ≫
    (Po ◁ (Qo ◁ (ρ_ Qo).hom)) =
    ((PtC) ▷ Po) ≫ padPair (EC true false) (EC true false) ≫ (Po ◁ (PtC)) :=
  (ofMat_unsquarePadMat Qo Po _).trans ((congrArg (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (Qo ⊗ Qo) ⊗ Po)
    (Y := Po ⊗ (Qo ⊗ Qo))) (cellJ_etf M d)).trans (ofMat_cornerPairMat Qo Po _ _))

/-- The unit-free reading of the left lift through the mirror probe is the compressed pair passage. -/
theorem cellJ_hft :
    ((Po ◁ (ρ_ Po).inv) ▷ Qo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _)
    (JTft) ≫
    (Qo ◁ (Po ◁ (ρ_ Po).hom)) =
    ((PfC) ▷ Qo) ≫ padPair (EC false true) (EC false true) ≫ (Qo ◁ (PfC)) :=
  (ofMat_unsquarePadMat Po Qo _).trans ((congrArg (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (Po ⊗ Po) ⊗ Qo)
    (Y := Qo ⊗ (Po ⊗ Po))) (cellJ_eft M d)).trans (ofMat_cornerPairMat Po Qo _ _))

/-- The unit-free reading of the left lift through the left probe is the compressed pair passage. -/
theorem cellJ_hff :
    ((Po ◁ (ρ_ Po).inv) ▷ Po) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _)
    (JTff) ≫
    (Po ◁ (Po ◁ (ρ_ Po).hom)) =
    ((PfC) ▷ Po) ≫ padPair (EC false false) (EC false false) ≫ (Po ◁ (PfC)) :=
  (ofMat_unsquarePadMat Po Po _).trans (ofMat_cornerPairMat Po Po _ _)

/-- `P_DD` of `D_R` passes the passage of the mirror pair through the left letter (Lemma 13.3). -/
theorem cellJ_ctf (c : FineCut d.conjMirror) :
    ((PtC) ▷ Po) ≫ padPair (EC true false) (EC true false) =
    padPair (EC true false) (EC true false) ≫ (Po ◁ (PtC)) := by
  have h := congrArg PassedCarrier.mat (c.cPair_letter true false)
  simp only [FineCut.cPairLetter, FineCut.cPair, FineCut.cExch, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft,
    PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_associator_hom, PassedCarrier.mat_associator_inv, PassedCarrier.mat_ofMat] at h
  ext1
  simp only [padPair, SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft,
    SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight, SymPlGH.Evaluation.Frames.Coord.mat_associator_hom,
    SymPlGH.Evaluation.Frames.Coord.mat_associator_inv, SymPlGH.Evaluation.Frames.Coord.mat_ofMat]
  exact h

/-- `P_DD` of `D_L` passes the passage of the left pair through the left letter (Lemma 13.3). -/
theorem cellJ_cff (c : FineCut d.conjMirror) :
    ((PfC) ▷ Po) ≫ padPair (EC false false) (EC false false) =
    padPair (EC false false) (EC false false) ≫ (Po ◁ (PfC)) := by
  have h := congrArg PassedCarrier.mat (c.cPair_letter false false)
  simp only [FineCut.cPairLetter, FineCut.cPair, FineCut.cExch, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft,
    PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_associator_hom, PassedCarrier.mat_associator_inv, PassedCarrier.mat_ofMat] at h
  ext1
  simp only [padPair, SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft,
    SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight, SymPlGH.Evaluation.Frames.Coord.mat_associator_hom,
    SymPlGH.Evaluation.Frames.Coord.mat_associator_inv, SymPlGH.Evaluation.Frames.Coord.mat_ofMat]
  exact h

set_option hygiene false in
local notation "JPT" => cellJPassT M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

/-- **The compression of the reading of the passage of `X_t ⊗ X_f` to the host letters is the host cable compressed to
the total-zero range** at every fine cut of the conjugate-mirror datum (Section 15; Lemma 15.16): the own
passages are the native self-passages, the realised mixed passages agree with `τ` and `R_0 = τ^*` on the total-zero
pairs, and the twist carries the host cable to the passage of the two pairs. -/
theorem cellJPassT_coord (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat ((adjC (Φi) ▷ (QCn).Xo) ≫
        JPT ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)) := by
  have key := coord_pairJoin (UT) (UF) (PtC) (PfC)
    (cellJ_hut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellLiftU_false_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.totalZeroPair_idem true).eq)
    (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.totalZeroPair_idem false).eq) (EC true true) (EC true false)
    (EC false true) (EC false false) _ _ _ _
    (cellJ_htt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellJ_htf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellJ_hft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellJ_hff M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellJ_ctf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw c)
    (cellJ_cff M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw c) (twist Qo Po (Φτ))
  refine ((congrArg SymPlGH.Evaluation.Frames.Coord.mat key).trans ?_).trans
    (congrArg PassedCarrier.mat c.cTotalZero_cable3_twin).symm
  simp only [padPair, Fine.cablePass', Fine.twist, coord_dagger_mat, cellΦτ,
    SymPlGH.Evaluation.Frames.Coord.mat_tensorHom,
    SymPlGH.Evaluation.Frames.Coord.mat_id, SymPlGH.Evaluation.Frames.Coord.mat_comp,
    SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft, SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight,
    SymPlGH.Evaluation.Frames.Coord.mat_associator_hom, SymPlGH.Evaluation.Frames.Coord.mat_associator_inv,
    SymPlGH.Evaluation.Frames.Coord.mat_ofMat, FineCut.cTwin, FineCut.cPairCable, FineCut.cPass, cWordPass,
    FineCut.cExch, FineCut.cTwist, FineCut.cPair, PassedCarrier.mat_adj, PassedCarrier.mat_tensorHom,
    PassedCarrier.mat_id, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft, PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_associator_hom, PassedCarrier.mat_associator_inv, PassedCarrier.mat_ofMat]
  rfl

end SymPlGH.Evaluation.Odd.Record
