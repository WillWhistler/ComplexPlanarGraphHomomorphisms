module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCutSlice
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The block of a padded tensor product of maps, at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the padding: the padded maps `1_M (φ ⊗ 1_A) 1_H`), Lemma 15.17 (the
tensor rules of the reading at the last pair of slots; the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut).

For actual `φ : u → w` and `ψ : A → A'`, the block at the copied point pair `p` of `S (φ ⊗ ψ) Sᵛ` is
`uᴴ u ((Σ_τ B_(τ p) ⊗ ((Σ_σ C_(σ τ) ⊗ ψ_σ) (φ_τ ⊗ 1))) ⊗ 1)` (`padBlock_tensorHom`), with `u` the block at `(p, p)`
of the passage of the frame past `W (w A') Wᵛ`, `B`, `C` the blocks of the passages past `W` and the base word of `w`,
and `φ_τ`, `ψ_σ` the blocks of the readings of `φ`, `ψ`: every pin `τ` reached from `p` through `W` enters.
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


section PadTensorHom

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

open scoped Notation.WRH_WLM RNatCell.Notation.WCb_FPb_etc Notation.TW_THm

set_option maxHeartbeats 800000 in
/-- **The block of a padded tensor product of maps** (Lemmas 15.16 and 15.17): for actual `φ : u → w` and
`ψ : A → A'`, `padBlock (φ ⊗ ψ) = uᴴ u ((Σ_τ B_(τ p) ⊗ ((Σ_σ C_(σ τ) ⊗ ψ_σ) (φ_τ ⊗ 1))) ⊗ 1)`, with `u` the block at
`(p, p)` of the passage of the frame past `W (w A') Wᵛ`, `B`, `C` the blocks of the passages past `W` and the base
word of `w`, and `φ_τ`, `ψ_σ` the blocks of the readings. -/
theorem padBlock_tensorHom (h_vv : V * Vᴴ = 1) {u w A A' : EW} {φ : u ⟶ w} {ψ : A ⟶ A'} (hφ : φ ∈ (EActC).actual)
    (hψ : ψ ∈ (EActC).actual) :
    (show Matrix (Fine.wordTy (YB) (ZW (TW w A'))) (Fine.wordTy (YB) (ZW (TW u A))) ℂ from (PBk (THm φ ψ))) =
      HMul.hMul (β := Matrix (Fine.wordTy (YB) (ZW (TW w A'))) (Fine.wordTy (YB) (ZW (TW u A))) ℂ)
        ((passageBlock (FPb (ZW (TW w A'))) (pt) (pt))ᴴ * passageBlock (FPb (ZW (TW w A'))) (pt) (pt))
        ((∑ τ : TUP, passageBlock (FPb (LV)) τ (pt) ⊗ₖ
            ((∑ σ : TUP, passageBlock (FPb ((BW) w)) σ τ ⊗ₖ pointBlock σ ((CR) ψ)) *
              (pointBlock τ ((CR) φ) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((BW) A)) (Fine.wordTy (YB) ((BW) A)) ℂ)))) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (LVd)) (Fine.wordTy (YB) (LVd)) ℂ)) := by
  have hT0 : (THm φ ψ) ∈ (EActC).actual := Detectors.Alpha.actual_tensorHom (EActC) hφ hψ
  have h := pointBlock_cellRead_padCut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw h_vv hT0
  have hP : (show Matrix (Fine.wordTy (YB) (ZW (TW w A'))) (Fine.wordTy (YB) (ZW (TW u A))) ℂ from
        (PBk (THm φ ψ))) = pointBlock (pt) ((CR) (PadM (THm φ ψ))) := rfl
  have hdT := cellRead_pinDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hT0
  have hdA := cellRead_pinDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hψ
  have hcV := framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ (LV)
  have hcw := framePassage_magic_base M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ hl₀ r₀ hr₀ ((BW) w)
  have hT : (CR) (THm φ ψ) = ltensorMat (FPb ((BW) w)) ((CR) ψ) *
      rtensorMat ((CR) φ) (Fine.wordTy (YB) ((BW) A)) :=
    cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hφ
      hψ
  have hτ : ∀ τ : TUP, pointBlock τ ((CR) (THm φ ψ)) =
      (∑ σ : TUP, passageBlock (FPb ((BW) w)) σ τ ⊗ₖ pointBlock σ ((CR) ψ)) *
        (pointBlock τ ((CR) φ) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((BW) A)) (Fine.wordTy (YB) ((BW) A)) ℂ)) := by
    intro τ
    rw [hT]
    refine (Fine.pointBlock_mul_pinDiag (Fine.ltensorMat_pinDiag_of_magic hcw hdA) _ τ).trans ?_
    rw [Fine.pointBlock_ltensorMat_of_magic hcw hdA]
    congr 1
  rw [hP, h]
  congr 2
  refine (Fine.pointBlock_ltensorMat_of_magic hcV hdT _).trans (Finset.sum_congr rfl fun τ _ => ?_)
  rw [hτ τ]

end PadTensorHom

end SymPlGH.Evaluation.Odd.Record
