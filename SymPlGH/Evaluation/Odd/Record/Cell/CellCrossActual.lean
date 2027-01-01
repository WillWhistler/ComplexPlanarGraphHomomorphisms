module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Chains.CrossingActual
public import SymPlGH.Evaluation.Odd.Detectors.ChartDataInl
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The joint crossing at the cell of the last pair of slots is actual (Section 15)

Lemmas 15.16 and 15.17 (once the joint crossing `C` of the two probes exists, it is actual), Section 15 (every `z_c`
is a full projection of rank `m d_α` in the block over `M_(d_α)`), Lemma 13.19 (a nonzero scalar of the field keeps
a member opened).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the chains of the cell with the projection
letters (`cellExt`), with the corner data `hVe`, `hpe`, `hVz` of the cell:

* `cellExtAct_fieldSmul`: a nonzero value of the coefficient field keeps a supported actual map at the cell actual;
* `cellBaseGram`, `cell_ext_gram`: **the Gram of the cup cut by the position `e = z^L_{l₀} z^R_{r₀}` of the cell is the
  scalar `|S| |T| / q`**, the rank fraction of the position on the wire (`trace_wire_cell`), on the words of the
  chains and on the words with the projection letters;
* `cellLastCross_actual`: **the joint crossing at the cell is actual** (`crossing_actual_of_gram`), the inverse
  `q / (|S| |T|)` of the Gram being a value of the field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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

open scoped RNatCell.Notation.Core Notation.ExtC Notation.PRC

set_option hygiene false in
local notation "BDag" => ReadWords.dagger (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

open scoped RNatCell.Notation.EDagC RNatCell.Notation.EActC

set_option hygiene false in
local notation "Wire" => (carrierData O.res M.L1 hV hp pL1).letter

set_option hygiene false in
local notation "Pos" => M.cellPos O hV (l₀, r₀)

/-! ### Field scalars at the cell -/

include M l₀ hl₀ r₀ hr₀ hw in
/-- **A nonzero value of the field keeps a supported actual map at the cell actual** (Lemma 13.19: a nonzero scalar of
the field keeps a member opened). -/
theorem cellExtAct_fieldSmul (t : D.presentation.field.K) (ht : t ≠ 0)
    {Y Z : ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)}
    {g : Y ⟶ Z} (hg : g ∈ (EActC).actual) : D.presentation.field.complexEmbedding t • g ∈ (EActC).actual := by
  obtain ⟨g₀, hg₀, e⟩ := hg
  have hs := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    (C := C) (finite := finite)).smul ht hg₀
  refine ⟨_, hs, ?_⟩
  rw [ReadWords.smul_hom, ReadWords.smul_hom, e]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-! ### The Gram of the cut cup at the cell -/

/-- **The Gram of the cup cut by the position of the cell** (Lemma 15.17): on the words of the chains of the
cell, the cup `ev_W^*` of the wire cut by `e = z^L_{l₀} z^R_{r₀}` on its letter `W` has the Gram `|S| |T| / q`, the
right trace of the cut wire `eW` being `|S| |T| / q` times the trace of the corner (`trace_wire_cell`). -/
theorem cellBaseGram :
    CutCancel.gram (d := BDag) (Core).cup ((Core).zL (cellIdx₀) ≫ (Core).zR (cellIdx₀)) =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) • 𝟙 _ := by
  have htr : ∀ k : cornerAlg hV, ((BimCat.cutObj (Pos) (M.cellPos_central O hV (l₀, r₀)) (Wire)
      (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))).bim.right (MulOpposite.op k)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
    fun k => by
      rw [BimCat.trace_cutObj_right]
      exact M.trace_wire_cell O hV hp pL1 _ _ (M.outerFamily.sort_slotAt false l₀)
        (M.outerFamily.sort_slotAt true r₀) k
  have hMr := (BimCat.cutObj (Pos) (M.cellPos_central O hV (l₀, r₀)) (Wire) (M.cellPos_mul_self O hV (l₀, r₀))
    (M.cellPos_star O hV (l₀, r₀))).dualEv_gram htr
  have key := BimCat.cutCup_gram (M.cellPos_central O hV (l₀, r₀)) (M.cellPos_mul_self O hV (l₀, r₀))
    (M.cellPos_star O hV (l₀, r₀))
    (BimCat.cutι (Pos) (M.cellPos_central O hV (l₀, r₀)) (Wire) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.cellPos_star O hV (l₀, r₀)))
    (BimCat.cutι_iso (Pos) (M.cellPos_central O hV (l₀, r₀)) (Wire) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.cellPos_star O hV (l₀, r₀)))
    (BimCat.cutι_range (Pos) (M.cellPos_central O hV (l₀, r₀)) (Wire) (M.cellPos_mul_self O hV (l₀, r₀))
      (M.cellPos_star O hV (l₀, r₀))) hMr
  have hz : ((Core).zL (cellIdx₀) ≫ (Core).zR (cellIdx₀)).hom =
      BimCat.centralUnit (Pos) (M.cellPos_central O hV (l₀, r₀)) :=
    M.leftPosS_comp_rightPosS O hV (l₀, r₀)
  rw [← hz] at key
  apply InducedCategory.hom_ext
  exact key

/-- **The Gram of the cup cut by the position of the cell on the words with the projection letters.** -/
theorem cell_ext_gram :
    CutCancel.gram (d := EDagC) (ExtC).cup
        (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) • 𝟙 _ := by
  have h := ReadWords.gram_inlHom (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (B' := PRC)
    (Core).cup ((Core).zL (cellIdx₀) ≫ (Core).zR (cellIdx₀))
  rw [cellBaseGram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw,
    ChainData.inlHom_smul', ReadWords.inlHom_id] at h
  exact h

/-! ### The joint crossing at the cell is actual -/

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **The joint crossing at the cell is actual** (Lemma 15.17): the Gram of the cut cup is the nonzero scalar
`|S| |T| / q` (`cell_ext_gram`), whose inverse is a value of the field. -/
theorem cellLastCross_actual :
    cellLastCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz ∈ (EActC).actual := by
  set t : D.presentation.field.K := ((pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card *
    (q : D.presentation.field.K)⁻¹)⁻¹ with ht_def
  have ht : D.presentation.field.complexEmbedding t =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹)⁻¹ := by
    rw [ht_def, map_inv₀, map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]
  have ht0 : t ≠ 0 := fun h0 => (inv_ne_zero M.cellScale_ne) (by rw [← ht, h0, map_zero])
  exact (cellExtCornerE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
    hpe hVz).crossing_actual_of_gram M.cellScale_ne
    (cell_ext_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (fun hf => by
      rw [← ht]
      exact cellExtAct_fieldSmul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw t ht0 hf)

end SymPlGH.Evaluation.Odd.Record
