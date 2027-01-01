module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentReadsR
public import SymPlGH.Evaluation.Odd.Record.PaddedPassageCopy
public import SymPlGH.Evaluation.Odd.Detectors.CoreWords
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# The cell words of the words in the wire (Lemma 15.16 and Section 15)

Lemma 15.16, at the ordinary passages of the padding of the left shore of
the cell; Section 15 (a word is a tensor word `T = T_1 … T_n` in `W` and `Wᵛ`).

At an outer opening whose last two slots carry the cell, on the one-shore chains at the cell (`cellChainCore`):

* `cellWireRange`: the range of the padded word `M T Mᵛ` of a word `T` in `W` and `Wᵛ`;
* `exists_cellWireIsometry`: an isometry onto the range of its member `E_T` (`exists_isometry_of_projection`);
* `cellWireWord`: **the cell word of a word in the wire**: the word `T` of the chains at the cell with the cable of
  the chain and its mate through the letters of `T`, actual, unitary, natural for the product and the unit of the
  descended probe, and the isometry onto the range of `E_T`;
* `cellWireRangeR`, `exists_cellWireIsometryR`, `cellWireWordR`: the same at the mirror shore of the cell, with the
  cable of the mirror chain and its mate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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
  (h_vv : V * Vᴴ = 1)

set_option quotPrecheck false in
local notation "Shc" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores
local notation "rlc" =>
  cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
local notation "actc" => cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite
local notation "Corec" =>
  cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
local notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort

/-- **The range of the padded word `M T Mᵛ`** of a word `T` in the wire, at the cell. -/
abbrev cellWireRange (T : List Bool) :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M false)) (wordRange (Shc).read (rlc) ((Corec).wordObj T)))
    (rlc (.Md false))

include h_vv in
/-- **An isometry onto the range of the member `E_T`** of the padded word of a word in the wire. -/
theorem exists_cellWireIsometry (T : List Bool) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)))
      (cellWireRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        T).base) (Fin k) ℂ),
      ιᴴ * ι = 1 ∧ ι * ιᴴ = padRangeMember (Bc)
        (cellWireRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (padRangeMember_conjTranspose (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)
    (padRangeMember_mul_self (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)

/-- **The cell word of a word in the wire** (Lemma 15.16): the word `T` in `W` and `Wᵛ` of the chains at the cell,
with the cable of the chain and its mate through its letters as the passage of the descended probe of the left shore,
and an isometry onto the range of the member `E_T` of its padded word. -/
def cellWireWord (T : List Bool) :
    CellWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw where
  A := (Corec).wordObj T
  cP := (Corec).cablePassage (Corec).leftPassage T
  actual := ChainCore.cablePassage_actual (Corec).leftPassage_actual T
  ur := ⟨congrArg InducedCategory.Hom.hom ((Corec).cablePassage (Corec).leftPassage T).unitary_left,
    congrArg InducedCategory.Hom.hom ((Corec).cablePassage (Corec).leftPassage T).unitary_right⟩
  hmul := congrArg InducedCategory.Hom.hom ((mulNatural_iff_rel _ _).mp
    (ChainCore.cablePassage_mul (Corec).P (Corec).leftPassage_mul T))
  hunit := congrArg InducedCategory.Hom.hom ((unitFlip_iff_rel _ _).mp
    (ChainCore.cablePassage_unit (Corec).P (Corec).leftPassage_unit T))
  K := Fin (exists_cellWireIsometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose
  ι := (exists_cellWireIsometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose
  iso := (exists_cellWireIsometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose_spec.1
  range := (exists_cellWireIsometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose_spec.2

/-! ### The mirror shore -/

/-- **The range of the padded word `M T Mᵛ`** of a word `T` in the wire, at the mirror shore of the cell. -/
abbrev cellWireRangeR (T : List Bool) :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M true)) (wordRange (Shc).read (rlc) ((Corec).wordObj T)))
    (rlc (.Md true))

include h_vv in
/-- **An isometry onto the range of the member `E_T`** of the padded word of a word in the wire, at the mirror
shore. -/
theorem exists_cellWireIsometryR (T : List Bool) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)))
      (cellWireRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        T).base) (Fin k) ℂ),
      ιᴴ * ι = 1 ∧ ι * ιᴴ = padRangeMember (Bc)
        (cellWireRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (padRangeMember_conjTranspose (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)
    (padRangeMember_mul_self (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)

/-- **The cell word of a word in the wire at the mirror shore** (Lemma 15.16): the word `T` in `W` and `Wᵛ` of the
chains at the cell, with the cable of the mirror chain and its mate through its letters as the passage of the
descended probe of the mirror shore, and an isometry onto the range of the member `E_T` of its padded word. -/
def cellWireWordR (T : List Bool) :
    CellWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw where
  A := (Corec).wordObj T
  cP := (Corec).cablePassage (Corec).rightPassage T
  actual := ChainCore.cablePassage_actual (Corec).rightPassage_actual T
  ur := ⟨congrArg InducedCategory.Hom.hom ((Corec).cablePassage (Corec).rightPassage T).unitary_left,
    congrArg InducedCategory.Hom.hom ((Corec).cablePassage (Corec).rightPassage T).unitary_right⟩
  hmul := congrArg InducedCategory.Hom.hom ((mulNatural_iff_rel _ _).mp
    (ChainCore.cablePassage_mul (Corec).Q (Corec).rightPassage_mul T))
  hunit := congrArg InducedCategory.Hom.hom ((unitFlip_iff_rel _ _).mp
    (ChainCore.cablePassage_unit (Corec).Q (Corec).rightPassage_unit T))
  K := Fin (exists_cellWireIsometryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose
  ι := (exists_cellWireIsometryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose
  iso := (exists_cellWireIsometryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose_spec.1
  range := (exists_cellWireIsometryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv T).choose_spec.choose_spec.2

end SymPlGH.Evaluation.Odd.Record
