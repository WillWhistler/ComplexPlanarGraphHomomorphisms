module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadTensorHom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadKron
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCentreRead
public import SymPlGH.Evaluation.Odd.Fine.PadBlockTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The trace of a padded map cut by the position of the cell, whiskered by its word (Lemmas 15.16 and 15.17)

Lemma 15.16 (the padding: the padded maps `1_M (φ ⊗ 1_A) 1_H`), Lemma 15.17
(the reading at the last pair of slots; the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut;
the maps cut by `e` live over the copied point pair `p`).

* `cellPad_mat_trace`: the bimodule matrix of a padded endomorphism has trace `tr Π² · tr padBlock`;
* `padBlock_trace_cut`, `padBlock_trace_tensor_cut`: for maps fixed by the position `e` of the cell on both sides of
  their targets only their blocks at `p` enter: `tr padBlock φ = tr B_(p p) · tr D_(p p) · tr φ_p` and
  `tr padBlock (φ ⊗ ψ) = tr B_(p p) · tr D_(p p) · tr ψ_p · tr φ_p`, with `B`, `D` the blocks of the passages of the
  frame past `W` and `Wᵛ`;
* **`cellPad_mat_trace_whiskerRight_cut`**: for a word `w` on which `e` acts equally on both sides and an actual
  `χ : w → w` fixed by `e` on both sides, `tr mat (S (χ ▷ w) Sᵛ) = tr mat (S (e ▷ w) Sᵛ) · tr χ_p`, with `e ▷ w` the
  left action of `e` on `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


section ActOnSelf

variable {K : Type*} [Category K] [MonoidalCategory K]

/-- **A map fixed by the right action of a closed arrow, whiskered by its object, is its tensor product with the left
action**: `χ ▷ w = χ ⊗ (o ▷ w)` when `χ ≫ ract o w = χ`. -/
theorem whiskerRight_self_eq_tensor_lact (o : 𝟙_ K ⟶ 𝟙_ K) {w : K} {χ : w ⟶ w} (h : χ ≫ Pair.ract o w = χ) :
    χ ▷ w = χ ⊗ₘ Pair.lact o w := by
  have e : Pair.ract o w ▷ w = w ◁ Pair.lact o w := by
    simp only [Pair.ract, Pair.lact]
    monoidal
  calc χ ▷ w = (χ ≫ Pair.ract o w) ▷ w := by rw [h]
    _ = χ ⊗ₘ Pair.lact o w := by rw [comp_whiskerRight, e, MonoidalCategory.tensorHom_def]

end ActOnSelf

section PadTensorTrace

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

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.BWd_eQ_etc
  RNatCell.Notation.BB_3 RNatCell.Notation.CR_2 RNatCell.Notation.BW RNatCell.Notation.PB RNatCell.Notation.YB_3
  Notation.LetM Notation.LetH RNatCell.Notation.EDagC RNatCell.Notation.passc Notation.PW_PadM RNatCell.Notation.PBk
  RNatCell.Notation.TUP RNatCell.Notation.PT Notation.pt_LM_etc

set_option hygiene false in
local notation "PTMw" w => (show Matrix ((Fine.wordTy (YB) ((BW) (LM)) × Fine.wordTy (YB) ((BW) w)) × TUP)
  (TUP × (Fine.wordTy (YB) ((BW) (LM)) × Fine.wordTy (YB) ((BW) w))) ℂ from (PT) (MW w))

open scoped Notation.WRH_WLM RNatCell.Notation.WCb_FPb_etc Notation.TW_THm RNatCell.Notation.PosE Notation.PrC

set_option hygiene false in
local notation "kap" => (passageBlock (FPb (LV)) (pt) (pt)).trace * (passageBlock (FPb (LVd)) (pt) (pt)).trace

set_option maxHeartbeats 800000 in
/-- **The trace of the bimodule matrix of a padded endomorphism** (Lemmas 15.16 and 15.17): `tr Π² · tr padBlock φ`. -/
theorem cellPad_mat_trace (h_vv : V * Vᴴ = 1) {u : EW} {φ : u ⟶ u} (hφ : φ ∈ (EActC).actual) :
    (BimCat.mat (PadM φ).hom).trace = (PrC * PrC).trace * (PBk φ).trace := by
  have hm := cellPad_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    hφ
  have hx := cellPadXi_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv u
  have hc := padBlock_cut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    hφ
  have hi := padBlock_id_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv u
  have hcl : (PBk (𝟙 u)) * (PBk φ) = (PBk φ) := by
    conv_lhs => rw [hc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, ← hc]
  rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hx, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hcl,
    Matrix.trace_kronecker]

set_option maxHeartbeats 800000 in
/-- The block at `p` of a map fixed by `e` on the right of its target is fixed by `C_(p p)ᴴ C_(p p)`, `C` the block
of the passage of the frame past the base word of the target. -/
theorem pointBlock_fix_of_ract (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual)
    (hr : φ ≫ Pair.ract (PosE) w = φ) :
    (passageBlock (FPb ((BW) w)) (pt) (pt))ᴴ * passageBlock (FPb ((BW) w)) (pt) (pt) *
      pointBlock (pt) ((CR) φ) = pointBlock (pt) ((CR) φ) := by
  have hfix := cellRead_fix_of_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hφ hr
  ext a b
  refine Eq.trans ?_ (hfix a b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, pointBlock_apply]

set_option maxHeartbeats 800000 in
/-- **The trace of the padded block of a map cut by the position of the cell** (Lemmas 15.16 and 15.17):
`tr padBlock φ = tr B_(p p) · tr D_(p p) · tr φ_p` for an actual `φ` fixed by `e` on both sides of its target. -/
theorem padBlock_trace_cut (h_vv : V * Vᴴ = 1) {w : EW} {φ : w ⟶ w} (hφ : φ ∈ (EActC).actual)
    (hl : φ ≫ Pair.lact (PosE) w = φ) (hr : φ ≫ Pair.ract (PosE) w = φ) :
    (PBk φ).trace = (kap) * (pointBlock (pt) ((CR) φ)).trace := by
  have hVw : ∀ A₁ C₁ : TUP, passageBlock (FPb (Word.tensor (LV) ((BW) w))) A₁ C₁ =
      ∑ H : TUP, passageBlock (FPb (LV)) H C₁ ⊗ₖ passageBlock (FPb ((BW) w)) A₁ H := fun A₁ C₁ =>
    CodeFamily.passageBlock_framePassage_tensor _ _ A₁ C₁
  have hZ : ∀ A₁ C₁ : TUP, passageBlock (FPb (ZW w)) A₁ C₁ =
      ∑ H : TUP, passageBlock (FPb (Word.tensor (LV) ((BW) w))) H C₁ ⊗ₖ passageBlock (FPb (LVd)) A₁ H :=
    fun A₁ C₁ => CodeFamily.passageBlock_framePassage_tensor _ _ A₁ C₁
  have hu : passageBlock (FPb (ZW w)) (pt) (pt) = Fine.cableBlock3 (FPb (LV)) (FPb ((BW) w)) (FPb (LVd)) (pt) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [hVw]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have h := pointBlock_cellRead_padCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw h_vv hφ
  have hg := cellRead_diag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hφ
  have hrow := cellRead_rows_of_lact M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hφ hl
  have hfix := pointBlock_fix_of_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hφ hr
  have ht := Fine.trace_padBlock_onePin
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ (LV))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ ((BW) w))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ (LVd)) (pt)
    (fun x x' a b h => hg x x' a b h) (fun x a j h => hrow x a j h) hfix
  change (pointBlock (pt) ((CR) (PadM φ))).trace = _
  rw [h, hu]
  exact ht

set_option maxHeartbeats 1600000 in
/-- **The trace of the padded block of a tensor product of two maps cut by the position of the cell**
(Lemmas 15.16 and 15.17): `tr padBlock (φ ⊗ ψ) = tr B_(p p) · tr D_(p p) · tr ψ_p · tr φ_p`. -/
theorem padBlock_trace_tensor_cut (h_vv : V * Vᴴ = 1) {w A : EW} {φ : w ⟶ w} {ψ : A ⟶ A}
    (hφ : φ ∈ (EActC).actual) (hψ : ψ ∈ (EActC).actual) (hl : φ ≫ Pair.lact (PosE) w = φ)
    (hr : φ ≫ Pair.ract (PosE) w = φ) (hrψ : ψ ≫ Pair.ract (PosE) A = ψ) :
    (PBk (THm φ ψ)).trace = (kap) * (pointBlock (pt) ((CR) ψ)).trace * (pointBlock (pt) ((CR) φ)).trace := by
  have hW := padBlock_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv hφ hψ
  have hwA : ∀ A₁ C₁ : TUP, passageBlock (FPb ((BW) (TW w A))) A₁ C₁ =
      ∑ H : TUP, passageBlock (FPb ((BW) w)) H C₁ ⊗ₖ passageBlock (FPb ((BW) A)) A₁ H := fun A₁ C₁ =>
    CodeFamily.passageBlock_framePassage_tensor _ _ A₁ C₁
  have hVw : ∀ A₁ C₁ : TUP, passageBlock (FPb (Word.tensor (LV) ((BW) (TW w A)))) A₁ C₁ =
      ∑ H : TUP, passageBlock (FPb (LV)) H C₁ ⊗ₖ passageBlock (FPb ((BW) (TW w A))) A₁ H := fun A₁ C₁ =>
    CodeFamily.passageBlock_framePassage_tensor _ _ A₁ C₁
  have hZ : ∀ A₁ C₁ : TUP, passageBlock (FPb (ZW (TW w A))) A₁ C₁ =
      ∑ H : TUP, passageBlock (FPb (Word.tensor (LV) ((BW) (TW w A)))) H C₁ ⊗ₖ passageBlock (FPb (LVd)) A₁ H :=
    fun A₁ C₁ => CodeFamily.passageBlock_framePassage_tensor _ _ A₁ C₁
  have hu : passageBlock (FPb (ZW (TW w A))) (pt) (pt) =
      Fine.cableBlock3 (FPb (LV)) (FPb ((BW) (TW w A))) (FPb (LVd)) (pt) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [hVw]
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hrow := cellRead_rows_of_lact M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hφ hl
  have hfix := pointBlock_fix_of_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hφ hr
  have hfixA := pointBlock_fix_of_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hψ hrψ
  have ht := Fine.trace_padBlock_tensor_onePin
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ (LV))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ ((BW) w))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ ((BW) A))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ ((BW) (TW w A)))
    (framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ (LVd)) hwA (pt)
    (fun x a j h => hrow x a j h) hfix hfixA
  refine (congrArg Matrix.trace hW).trans ?_
  rw [hu]
  exact ht

set_option maxHeartbeats 1600000 in
/-- **The trace of a padded map cut by the position of the cell, whiskered by its word** (Lemmas 15.16 and 15.17): for a
word `w` on which `e` acts equally on both sides and an actual `χ : w → w` fixed by `e` on both sides of its target, `tr
mat (S (χ ▷ w) Sᵛ) = tr mat (S (e ▷ w) Sᵛ) · tr χ_p`. -/
theorem cellPad_mat_trace_whiskerRight_cut (h_vv : V * Vᴴ = 1) {w : EW}
    (hlr : Pair.lact (PosE) w = Pair.ract (PosE) w) {χ : w ⟶ w} (hχ : χ ∈ (EActC).actual)
    (hl : χ ≫ Pair.lact (PosE) w = χ) (hr : χ ≫ Pair.ract (PosE) w = χ) :
    (BimCat.mat (PadM (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _ χ w)).hom).trace =
      (BimCat.mat (PadM (Pair.lact (PosE) w)).hom).trace * (pointBlock (pt) ((CR) χ)).trace := by
  have hea : Pair.lact (PosE) w ∈ (EActC).actual :=
    Chains.CornerActual.lact_mem (cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw) w
  have hidem : Pair.lact (PosE) w ≫ Pair.lact (PosE) w = Pair.lact (PosE) w := by
    rw [Pair.lact_comp]
    exact congrArg (fun o => Pair.lact o w) (cellPosE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw)
  have hel : Pair.lact (PosE) w ≫ Pair.lact (PosE) w = Pair.lact (PosE) w := hidem
  have her : Pair.lact (PosE) w ≫ Pair.ract (PosE) w = Pair.lact (PosE) w := by rw [← hlr, hidem]
  have hT : (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _ χ w) = THm χ (Pair.lact (PosE) w) :=
    whiskerRight_self_eq_tensor_lact (PosE) hr
  have hT0 : (THm χ (Pair.lact (PosE) w)) ∈ (EActC).actual := Detectors.Alpha.actual_tensorHom (EActC) hχ hea
  rw [hT, cellPad_mat_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      hT0, cellPad_mat_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv hea]
  have h1 := padBlock_trace_tensor_cut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hχ hea hl hr her
  have h2 := padBlock_trace_cut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hea hel her
  rw [h1, h2]
  ring

end PadTensorTrace

end SymPlGH.Evaluation.Odd.Record
