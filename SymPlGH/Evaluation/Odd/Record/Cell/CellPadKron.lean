module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadSlice
public import SymPlGH.Evaluation.Odd.Fine.PadKron
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The padded block recovered from the bimodule matrix of the padded map, at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16, Lemma 15.17 (the reading at the last pair of
slots), Lemma 15.17 (the pads `S = eW`, `Sᵛ = Wᵛe`).

The coordinates `Ξ_u` of a padded word over the copied point pair have the range projection `Π² ⊗ p_u`, with
`Π = (Π_(x₀) ι)(Π_(x₀) ι)ᴴ` on the tuples of all slots and `p_u` the block of the padded identity
(`cellPadXi_range`). Hence the bimodule matrix of a padded map determines its block:

* `padBlock_kron`: **`Ξ_w mat (S φ Sᵛ) Ξ_uᴴ = Π⁴ ⊗ padBlock φ`** for every actual `φ`;
  with `cellPad_mat_of_readsL₂`, a map `χ` read by two padded presentations as `Φ` has
  `Ξ_Y P_Yᴴ (Φ ⊗ 1) P_X Ξ_Xᴴ = Π⁴ ⊗ padBlock (χ ▷ 1)`.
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

section PadKron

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

open scoped Notation.WRH_WLM Notation.KwC_PPres_etc RNatCell.Notation.CPM

set_option hygiene false in
local notation "Xi" u => cellPadXi M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw u

open scoped Notation.PrC

set_option maxHeartbeats 500000 in
/-- **The coordinates of a padded word over the copied point pair have the range projection `Π² ⊗ p`**, `p` the block
of the padded identity, for a unitary corner. -/
theorem cellPadXi_range (h_vv : V * Vᴴ = 1) (u : EW) :
    (Xi u) * (Xi u)ᴴ = (PrC * PrC) ⊗ₖ (PBk (𝟙 u)) := by
  have hφ : (𝟙 u) ∈ (EActC).actual := (EActC).id_mem u
  have hpa : (PadM (𝟙 u)) ∈ (EActC).actual := (EActC).whiskerRight_mem _ ((EActC).whiskerLeft_mem _ hφ)
  have hl := cellRead_padCut_lSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv hφ
  have hr := cellRead_padCut_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv hφ
  have hf := eq_diagonal_kron_pointBlock hl hr
  have hact := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hpa
  have hR := Fine.pairReads_pairRead (B := BB) hact
  unfold cellRead at hf
  rw [hf] at hR
  have hm := Fine.mat_eq_pointCoord hR
  have hK := pointCoord_mul_conjTranspose (R := O.res) (hV := hV) (hp := hp) (P := PB) (pass := passc) h_vv
    ((BW) (PW u)) (pt)
  have e : BimCat.mat (ReadWords.extHom (fun a => ((Rng) a).j) (PadM (𝟙 u))).hom =
      BimCat.mat (ReadWords.extJ (fun a => ((Rng) a).j) (PW u)) * BimCat.mat (PadM (𝟙 u)).hom *
        (BimCat.mat (ReadWords.extJ (fun a => ((Rng) a).j) (PW u)))ᴴ := rfl
  rw [cellPad_mat_id, Matrix.mul_one] at e
  rw [e] at hm
  unfold cellPadXi
  rw [Matrix.conjTranspose_mul]
  calc _ = pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt) *
        (BimCat.mat (ReadWords.extJ (fun a => ((Rng) a).j) (PW u)) *
          (BimCat.mat (ReadWords.extJ (fun a => ((Rng) a).j) (PW u)))ᴴ) *
        (pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt))ᴴ := by simp only [Matrix.mul_assoc]
    _ = (pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt) *
          (pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt))ᴴ) *
        ((1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ (PBk (𝟙 u))) *
        (pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt) *
          (pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (pt))ᴴ) := by
        rw [hm]; unfold padBlock cellRead; simp only [Matrix.mul_assoc]; rfl
    _ = _ := by
        rw [hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_one]

end PadKron

end SymPlGH.Evaluation.Odd.Record
