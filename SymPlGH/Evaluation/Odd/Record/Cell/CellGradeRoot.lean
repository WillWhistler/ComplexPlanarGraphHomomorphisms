module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeIdempotents
public import SymPlGH.Evaluation.Odd.Record.PadGradePoints
public import SymPlGH.Evaluation.Odd.Fine.AtomCopyCoord
public import SymPlGH.Evaluation.Frames.CopyPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The root grade point of the code of each probe at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the code is spanned by its atoms; exactly one atom, the root, contains the unit
vector in its range), Lemma 15.17 (the grade zero of `G = G_R × G_L`), Lemma 15.17
(the unit is of grade zero).

On the square of the probe of each shore at the cell:

* `cellGradeVac`: the vacuum `η ⊗ η`; `cellGradeRootPt`: **the root point**, the vacuum cut by the code projection;
* `cellGradeAtomRoot`: the root atom `d.root b`; `cellGradeRootPt_reads_false`, `_true`: the padding reads the root
  point as `r^(-1/2) |I|` times the column of the root atom
  (`Fine.atomIso_vac`, the root line `P_g 1 = [g = root] 1` of the code data);
* `cellGradeRootPt_mem`, `cellGradeRootPt_minimal`, `cellGradeRootPt_ne_zero`: it is a nonzero read point of the range,
  minimal for the product of the code;
* `cellGradeRootIdx`, `cellGradeRootIdx_spec`: **the root grade `a₀`**, the grade point of which the root point is a
  nonzero multiple (`RangeFrobenius.exists_eq_smul_idem`); `(cellGradeRootIdx true, cellGradeRootIdx false)` is the
  zero grade `g₀` of the pair.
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
  Notation.DagW Notation.WdC Notation.Pb RNatCell.Notation.GCap RNatCell.Notation.GComp

variable (d : FineCodeData M.X S.charts.right S.charts.left)

open scoped RNatCell.Notation.GE RNatCell.Notation.At RNatCell.Notation.IF_IT_etc RNatCell.Notation.GMul
  RNatCell.Notation.SPadT RNatCell.Notation.RF RNatCell.Notation.UF_UT RNatCell.Notation.RP RNatCell.Notation.EI

set_option hygiene false in
local notation "NG" => cellGradeCount M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw d

set_option hygiene false in
local notation "SunitL" => cellPadS_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.SunitR

/-- **The vacuum of the square of the probe of each shore**: `η ⊗ η`. -/
abbrev cellGradeVac (b : Bool) : 𝟙_ _ ⟶ Pb ⊗ Pb := (λ_ (𝟙_ _)).inv ≫ ((PUnit₀) b ⊗ₘ (PUnit₀) b)

/-- **The root point of the code of each probe**: the vacuum cut by the code projection. -/
abbrev cellGradeRootPt (b : Bool) : 𝟙_ _ ⟶ Pb ⊗ Pb :=
  cellGradeVac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b ≫ (GE) b

set_option hygiene false in
local notation "RootPt" => cellGradeRootPt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw d

/-- The scalar of the reading of the root point: `r^(-1/2) |I|`. -/
abbrev cellGradeRootScalar (b : Bool) : ℂ :=
  ((Real.sqrt ((At) b).r : ℝ) : ℂ)⁻¹ * (Fintype.card (XoC b).ι : ℂ)

set_option hygiene false in
local notation "RS" => cellGradeRootScalar M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw d

/-- **The root atom of the code of each probe**: the atom of the code data containing the unit vector. -/
def cellGradeAtomRoot : ∀ b : Bool, ((At) b).G
  | false => d.root false
  | true => d.root true

set_option hygiene false in
local notation "AR" => cellGradeAtomRoot M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw d

end SymPlGH.Evaluation.Odd.Record
