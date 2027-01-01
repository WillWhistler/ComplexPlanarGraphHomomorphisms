module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamPadding
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireWords
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReads
public import SymPlGH.Evaluation.Odd.Fine.TwistPadding
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistChain
public import SymPlGH.Evaluation.Odd.Chains.BimTwistTransport
public import SymPlGH.Evaluation.Odd.Chains.ShoreWordsChain
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistChainT
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# Two letters pass the bent densities at every left shore of the family (Lemmas 15.16 and 13.27)

The proof of Lemma 15.16 at the ordinary passages, at the padding of every left
shore of the family; Lemma 13.27: the slot exchange carrying the slot of a left shore
to the slot `r₀` of the cell carries its padding to the padding of the left shore of the cell.

At a full corner (`V Vᴴ = 1`):

* `cellOrd`: the ordinary passage of the padding of the cell through the cell word of a word in the wire, on the
  coordinates of the fine support;
* `famWireTwist`, `famWordTwist`, `famWireMap`: for a slot permutation `g`, the twisted unitaries of the letters `W`,
  `Wᵛ` and of the words in the wire, from the words of the family to the words of the cell, and the transport
  `τ f = U f U*` of a map of words in the wire;

and for the left shore at the slot `j` of sort `true`:

* `cellSwap`, `cellSwap_slot`: the slot permutation exchanging `j` and the slot `r₀` of the cell;
* `famPadTwist`: the twisted unitary of the padded words `M T Mᵛ`;
* `cellChain_hom`, `cellMate_hom`, `famChain_hom`, `famMate_hom`: the chains of the left shores of the cell and at
  `j` in the words, and their genuine mates, are those of the shores;
* `famLetterPass_twist`: the chain and its mate at `j` and at the cell are intertwined (`twistChainPassage`,
  `twistMatePassage`);
* `famPadJ`, `famPadJ_iso`, `famLeft_reduces`: **the ordinary passage of the padding at `j` through a word in the
  wire reduces to that of the padding of the cell through the cell word of the word**, along the twisted unitary of
  the padded word (`twistCutDHost`, `twistChiPkgs`, `twistChiMatePkgs`);
* `famLeft_padMap`: the reading of the padded map `f⁺` through the twisted unitaries;
* `famLeft_pairReads`: **the cable of two letters of the bent passage of the padding at `j` passes the density of
  the bent state of `f⁺` literally on the range of the total-zero pair `P_DD`**, for every map whose transport to
  the cell is actual over the whole bank (`cell_pairReads` through `pairReads_of_frame`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (vtens bentCableMat bentState stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Density (vecOf)
open scoped Kronecker

/-- **A map read through an isometry and a commuting square**: from `J g = f J'` and `J' J'ᴴ = 1`,
`J'ᴴ g J = f` on the matrices of the coordinates. -/
theorem conj_mat_of_comm {A B A' B' : SymPlGH.Evaluation.Frames.Coord} {J : A ⟶ A'} {J' : B ⟶ B'} {f : A ⟶ B}
    {g : A' ⟶ B'}
    (h : J ≫ g = f ≫ J') (hJ : J' ≫ Coord.dagger.adjoint J' = 𝟙 B) :
    (Coord.mat J')ᴴ * Coord.mat g * Coord.mat J = Coord.mat f := by
  have h1 := congrArg Coord.mat h
  have h2 := congrArg Coord.mat hJ
  rw [Coord.mat_comp, Coord.mat_comp] at h1
  rw [Coord.mat_comp, Detectors.mat_dagger_adjoint, Coord.mat_id] at h2
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]

without_info_trees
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

/-- **The slot permutation exchanging a slot `j` of sort `true` with the slot `r₀` of the cell.** -/
def cellSwap (j : Fin (M.outerFamily.slotCount O.sort true)) : SlotPerm (S.outer.slotCount O.sort) :=
  Function.update (1 : SlotPerm (S.outer.slotCount O.sort)) true (Equiv.swap j r₀)

/-- The cell swap sends the slot `j` of the true sort to the slot `r₀`. -/
theorem cellSwap_slot (j : Fin (M.outerFamily.slotCount O.sort true)) :
    slotPerm O.sort (cellSwap M O r₀ j) (M.outerFamily.slotAt O.sort true j) =
      M.outerFamily.slotAt O.sort true r₀ := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellSwap]

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
set_option quotPrecheck false in
local notation "Shc" => (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores

without_info_trees
local notation "Corec" =>
  cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

without_info_trees
variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
local notation "Padc" =>
  cellPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

without_info_trees
local notation "CoordF" => SymPlGH.Evaluation.Frames.Coord

/-- **The ordinary passage of the padding of the cell through the cell word of a word in the wire**, on the
coordinates of the fine support of the cut. -/
abbrev cellOrd (T : List Bool) :
    Passage Coord.dagger (⟨pair.rightSupport⟩ : CoordF) ((Padc).toPaddingData.padObj ((Corec).wordObj T)) :=
  (Padc).toPaddingData.ordinaryPassage
    (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).cP

/-- **The twisted unitaries of the letters `W`, `Wᵛ`** under a slot permutation `g`, from the words of the family to
the words of the cell: the slot action on the opened wire and on its genuine dual. -/
def famWireTwist (g : SlotPerm (S.outer.slotCount O.sort)) : ∀ b : Bool, BimCat.TwistIso (cornerSlotAut O.res hV h_vv g)
    (Words.real (ReadWords.extRead (Act) (Fm).toShores.read) ((Ext).letter b))
    (Words.real (Shc).read ((Corec).letter b))
  | false => (twistCarrier O.res hV hp h_vv g M.L1 pL1).u
  | true => (twistCarrier O.res hV hp h_vv g M.L1 pL1).u.dual

/-- **The twisted unitary of a word in the wire** under a slot permutation `g`, from the words of the family to the
words of the cell. -/
abbrev famWordTwist (g : SlotPerm (S.outer.slotCount O.sort)) (T : List Bool) :=
  BimCat.wordTwistCore (Ext) (Corec)
    (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g) T

/-- **The transport of a map of words in the wire to the cell** under a slot permutation `g`: `τ f = U f U*` with the
twisted unitaries of the words. -/
def famWireMap (g : SlotPerm (S.outer.slotCount O.sort)) {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T') :
    (Corec).wordObj T ⟶ (Corec).wordObj T' :=
  InducedCategory.homMk (BimCat.TwistIso.transport
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g T)
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g T')
    f.hom)

without_info_trees
variable (j : Fin (M.outerFamily.slotCount O.sort true))

without_info_trees
set_option hygiene false in
local notation "gj" => cellSwap M O r₀ j

without_info_trees
set_option hygiene false in
local notation "Tw" => M.leftSide.twistProbe O hV hp h_vv (cellSwap M O r₀ j) (M.outerFamily.slotAt O.sort true j)
  (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true j)

without_info_trees
set_option hygiene false in
local notation "TwW" => M.leftSide.twistCutW O hV hp h_vv (cellSwap M O r₀ j) (M.outerFamily.slotAt O.sort true j)
  (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pL1

without_info_trees
set_option hygiene false in
local notation "TwD" => M.leftSide.twistCutD O hV hp h_vv (cellSwap M O r₀ j) (M.outerFamily.slotAt O.sort true j)
  (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL

without_info_trees
set_option hygiene false in
local notation "SDj" => (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true j)).toShoreData
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))

without_info_trees
set_option hygiene false in
local notation "SDc" => (M.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀)).toShoreData
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀))

without_info_trees
set_option hygiene false in
local notation "TwChainP" => M.leftSide.twistChainPassage O hV hp h_vv (cellSwap M O r₀ j)
  (M.outerFamily.slotAt O.sort true j) (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1
  pLv pAL (M.outerFamily.sort_slotAt true j)
  (M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
  (M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL _)
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀))

without_info_trees
set_option hygiene false in
local notation "TwMateP" => M.leftSide.twistMatePassage O hV hp h_vv (cellSwap M O r₀ j)
  (M.outerFamily.slotAt O.sort true j) (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1
  pLv pAL (M.outerFamily.sort_slotAt true j)
  (M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
  (M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL _)
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
  (M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt true r₀))

/-- **The twisted unitary of the padded word `M T Mᵛ`** from the padding at `j` to the padding of the cell. -/
abbrev famPadTwist (T : List Bool) :=
  (((TwW).u.tensor
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gj)
      T)).tensor (BimCat.Twisted.dual (TwW)).u)

without_info_trees
open scoped Notation.Actc

without_info_trees
open scoped Notation.FAct

without_info_trees
open scoped Notation.FHa

/-- The chain of the left shore at the cell is the chain of the shore at the slot `r₀`. -/
theorem cellChain_hom : ((Corec).leftPassage false).map.hom = (SDc).chainPassage.map :=
  ReadWords.Shores.shoreToWords_chain_hom (Shc) false (Actc)
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- The genuine mate of the chain of the left shore at the cell is that of the shore at the slot `r₀`. -/
theorem cellMate_hom : ((Corec).leftPassage true).map.hom = (SDc).matePassage.map :=
  ReadWords.Shores.shoreToWords_mate_hom (Shc) false (Actc)
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- The chain of the left shore at `j`, in the words with the projection letters, is the chain of the shore. -/
theorem famChain_hom : (((Sides) (.inl j)).letterPassage false).map.hom = (SDj).chainPassage.map :=
  (passageInl_letters_hom ((Fm).toShores.shoreToWords (.inl j) (FAct) ((FHa) (.inl j))).chainPassage).trans
    (ReadWords.Shores.shoreToWords_chain_hom (Fm).toShores (.inl j) (FAct) ((FHa) (.inl j)))

/-- The genuine mate of the chain of the left shore at `j`, in the words with the projection letters, is that of the
shore. -/
theorem famMate_hom : (((Sides) (.inl j)).letterPassage true).map.hom = (SDj).matePassage.map :=
  (passageInl_letters_hom ((Fm).toShores.shoreToWords (.inl j) (FAct) ((FHa) (.inl j))).matePassage).trans
    (ReadWords.Shores.shoreToWords_mate_hom (Fm).toShores (.inl j) (FAct) ((FHa) (.inl j)))

set_option maxHeartbeats 300000 in
/-- **The chain and its mate at `j` and at the cell are intertwined** by the twisted unitaries of the probe and of the
letters. -/
theorem famLetterPass_twist :
    BimCat.LetterPassTwist (Ext) (Corec)
      (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (gj))
      ((Sides) (.inl j)).letterPassage (Corec).leftPassage (Tw).P.u := by
  intro b
  cases b
  · exact BimCat.mat_comm_of_eq
      (famChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (cellChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (TwChainP).map.comm
  · exact BimCat.mat_comm_of_eq
      (famMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (cellMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (TwMateP).map.comm

/-- **The twisted unitary of the padded word `M T Mᵛ`** as a map of the padded coordinates, from the padding at `j` to
the padding of the cell. -/
def famPadJ (T : List Bool) :
    ((Pad) (.inl j)).toPaddingData.padObj ((Ext).wordObj T) ⟶ (Padc).toPaddingData.padObj ((Corec).wordObj T) :=
  Coord.ofMat
    (famPadTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T).U

/-- The twisted unitary of the padded word is an isometry of the padded coordinates. -/
theorem famPadJ_iso (T : List Bool) :
    famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T ≫
      Coord.dagger.adjoint
        (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T) =
      𝟙 _ :=
  Coord.hom_ext
    (famPadTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T).adj_mul

without_info_trees
set_option hygiene false in
local notation "hcpij" => M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
  (M.outerFamily.sort_slotAt true j)

without_info_trees
set_option hygiene false in
local notation "hcpic" => M.shore_hcpi O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL _

without_info_trees
set_option hygiene false in
local notation "Qj" => M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv pAL
  (M.outerFamily.sort_slotAt true j)

without_info_trees
set_option hygiene false in
local notation "Qc" => M.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
  (M.outerFamily.sort_slotAt true r₀)

set_option maxHeartbeats 600000 in
/-- **The ordinary passage of the padding at `j` through a word in the wire reduces to that of the padding of
the cell through the cell word of the word**, along the twisted unitary of the padded word. -/
theorem famLeft_reduces (T : List Bool) :
    Detectors.CarrierReduces
      (((Pad) (.inl j)).toPaddingData.ordinaryPassage ((Ext).cablePassage ((Sides) (.inl j)).letterPassage T)).map
      (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).map
      (Coord.dagger.adjoint
        (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
          T)) := by
  refine wordPadding_ordinaryPassage_reduces O.res hV hp h_vv (gj) M.DL pDL
    (read₁ := ReadWords.extRead (Act) (Fm).toShores.read) (m₁ := Sum.inl (.M (.inl j)))
    (h₁ := Sum.inl (.Md (.inl j))) (x₁ := Sum.inl (.P (.inl j))) (read₂ := (Shc).read) (m₂ := .M false)
    (h₂ := .Md false) (x₂ := .P false)
    (famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl j))
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀)).k
    _ _ _ _ _ _ _ _ _ ?_ ?_ _ _ _ _ _ _ _ _ _ ?_ ?_
    (TwD).u (TwW).u (Tw).P.u (BimCat.Twisted.dual (TwW)).u ?_ ?_ ?_
    ((Ext).cablePassage ((Sides) (.inl j)).letterPassage T) ((Corec).cablePassage (Corec).leftPassage T)
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gj)
      T) ?_
  · exact ((Pad) (.inl j)).left_cancel
  · exact ((Pad) (.inl j)).right_cancel
  · exact (Padc).left_cancel
  · exact (Padc).right_cancel
  · exact (M.leftSide.twistCutDHost O hV hp h_vv (gj) (M.outerFamily.slotAt O.sort true j)
      (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true j)).comm
  · exact (M.leftSide.twistChiPkgs O hV hp h_vv (gj) (M.outerFamily.slotAt O.sort true j)
      (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true j) (hcpij) (hcpic) (Qj) (Qc)).comm
  · exact (M.leftSide.twistChiMatePkgs O hV hp h_vv (gj) (M.outerFamily.slotAt O.sort true j)
      (M.outerFamily.slotAt O.sort true r₀) (cellSwap_slot M O r₀ j) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true j) (hcpij) (hcpic) (Qj) (Qc)).comm
  · exact BimCat.cablePassage_twist_core (Ext) (Corec)
      (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (gj))
      ((Sides) (.inl j)).letterPassage (Corec).leftPassage (Tw).P.u
      (famLetterPass_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ j) T

set_option maxHeartbeats 1500000 in
/-- **The padded map of `f` is read through the twisted unitaries** by the padded map of its transport:
`(τ f)⁺ U_T = U_T' f⁺`. -/
theorem famLeft_padMap {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T') :
    famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T ≫
        (Padc).toPaddingData.padMap
          (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
            (gj) f) =
      ((Pad) (.inl j)).toPaddingData.padMap f ≫
        famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T' :=
  Coord.hom_ext (whisker_twist (TwW).u (BimCat.Twisted.dual (TwW)).u
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gj)
      T)
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gj)
      T')
    f.hom _ (BimCat.TwistIso.transport_comm _ _ _))

without_info_trees
local notation "Pc" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
without_info_trees
local notation "passc" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)
without_info_trees
local notation "Bc" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort
without_info_trees
local notation "fullc" => Fine.frameAct O.res hV hp (Pc) (passc) (Bc)

set_option maxHeartbeats 500000 in
/-- **Two letters pass the bent densities at the padding of a left shore of the family** (Lemma 15.16,
at the padded passage; Lemma 13.27): for words `T`, `T'` in the wire and a map `f` whose transport to the cell is
actual over the whole bank, the cable of two letters of the bent passage of the ordinary passages of the padding at
`j` passes the density of the bent state of `f⁺` literally on the range of the total-zero pair `P_DD` of the fine
strand. -/
theorem famLeft_pairReads (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
    {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint
        (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          T).padRange.j ≫
      CellWord.padHom
        (W := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T)
        (W' := cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T')
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
          (gj) f) ≫
      (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T').padRange.j) ∈ (fullc).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport false ×
      FineProbeLabel pair.rightSupport pair.leftSupport false → ℂ) :
    successiveCablePassage
        (Detectors.PaddingPresentations.bentMat ((Pad) (.inl j))
          (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T) T T')
        (Detectors.PaddingPresentations.bentMat ((Pad) (.inl j))
          (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T) T T') *ᵥ
        vtens (d.totalZeroPair false *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))
            (star (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f))
          (star (stateCol (paddedBent ((Pad) (.inl j)).toPaddingData f)))))
        (d.totalZeroPair false *ᵥ x) := by
  have h := cell_pairReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer d (cellWireWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv) hf x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.pairReads_of_frame ((Pad) (.inl j))
    (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T)
    (famPadJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j T')
    (famLeft_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T)
    (famLeft_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
      T')
    (conj_mat_of_comm
      (famLeft_padMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
        f)
      (famPadJ_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ j
        T'))
    h

end SymPlGH.Evaluation.Odd.Record
