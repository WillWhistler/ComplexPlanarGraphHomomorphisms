module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadSlice
public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The block of a padded map sliced by the return block of `W` and a pin block of `Wᵛ`, at the cell (Lemma 15.17)

Lemma 15.17 (the tensor rules of the reading at the last pair of slots), Lemma 15.17 (the pads
`S = eW`, `Sᵛ = Wᵛe`), Lemma 15.17 (`e` the indicator of the copied point pair `p`).

On the base word `W w Wᵛ` the block at `p` of `S φ Sᵛ` is `uᴴ u (block_p (W ◁ φ) ⊗ 1)` (`pointBlock_cellRead_padCut`).
With `B`, `C`, `D` the blocks of the passages of the frame past `W`, the base word of `w` and `Wᵛ`:

* `framePassage_magic_base`: the passage of the frame past any base word is magic;
* **`padBlock_cutSlice`**: `(B_(p p) ⊗ 1 ⊗ D_(p τ)) · padBlock φ = B_(p p) ⊗ (C_(τ p) φ_p) ⊗ D_(p τ)` for every actual
  `φ` and pin `τ`: the block of `φ` at `p`, moved to `τ` through `w`, is read off the padded block.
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

section PadCutSlice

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

open scoped Notation.WRH_WLM RNatCell.Notation.WCb_FPb_etc

include l₀ hl₀ r₀ hr₀ in
/-- **The passage of the frame of the last two slots past any base word is a magic array** (Lemma 15.17). -/
theorem framePassage_magic_base (w : BWd) : CheckerboardBlockProjections (FPb w) := by
  have hne := cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀
  have key : ∀ s t : Bool, s ≠ t → ∀ (a c : S.outer.X s) (a' c' : S.outer.X t),
      passageBlock (((WCb) w).pass s) a c * passageBlock (((WCb) w).pass t) a' c' =
        passageBlock (((WCb) w).pass t) a' c' * passageBlock (((WCb) w).pass s) a c := by
    intro s t hst
    cases s <;> cases t
    · exact absurd rfl hst
    · exact outer_blocks_commute _
    · intro a c a' c'
      exact (outer_blocks_commute _ a' c' a c).symm
    · exact absurd rfl hst
  refine Opened.cablePass_magic _ (fun i => ((WCb) w).magic _) ?_
  intro i j hij a c a' c'
  have hij' : Fine.lastTwo O.sort i ≠ Fine.lastTwo O.sort j := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hne
    · exact fun h => hne h.symm
    · exact absurd rfl hij
  exact key _ _ hij' a c a' c'

end PadCutSlice

end SymPlGH.Evaluation.Odd.Record
