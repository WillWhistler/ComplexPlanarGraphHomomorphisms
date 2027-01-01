module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Fine.PadSlice
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The slice of a padded block by the return block of the left pad, at the cell (Lemma 15.17)

Lemma 15.17 (the reading at the last pair of slots; the left tensor rule moves the pin through the
letters on the left), Lemma 15.17 (the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut), Lemma 15.17 (the
copied point pair).

The block `padBlock φ` over the copied point pair `p` of the reading of `S φ Sᵛ` mixes the blocks of `φ` at every pin
reached from `p` through the pad `S`. For any actual map `φ`:

* `cellRead_padM`: the reading of `S φ Sᵛ` by the two tensor rules;
* `cellRead_pinDiag`: the reading of an actual map is diagonal in the pins;
* **`padBlock_slice`**: `(u₀ ⊗ 1 ⊗ 1) · padBlock φ = (u₀ K_S) ⊗ block_p (φ ▷ Sᵛ)` after the reassociation, with
  `u₀` the block at `(p, p)` of the passage of the frame past the base word of `S` and `K_S` the block at `p` of the
  reading of the identity of `S`; the slice of the padded block isolates the block of `φ ▷ Sᵛ` at the copied pair.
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

section PadSlice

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

open scoped Notation.WRH_WLM

/-- **The reading at the cell of an actual map is diagonal in the pins** (Lemma 15.17): it commutes with the point
projections of the frame of the last two slots. -/
theorem cellRead_pinDiag {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    ∀ x x' a b, x ≠ x' → (CR) φ (x, a) (x', b) = 0 :=
  fun _ _ a b h => Codes.pinDiag_of_comm
    (fun t => cellRead_frameLeft M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw hφ t) h a b

end PadSlice

end SymPlGH.Evaluation.Odd.Record
