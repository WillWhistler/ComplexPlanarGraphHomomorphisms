module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftPairs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadsConj
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistChainT
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Two letters pass the bent densities at every mirror shore of the family (Lemmas 15.16 and 13.27)

The proof of Lemma 15.16 at the
ordinary passages, at the padding of every mirror shore of the family; Lemma 13.27 (the slot exchange
carrying the slot of a mirror shore to the slot `l₀` of the cell); Lemma 15.16 (the
mirror shores read on the wire `W` along the source identification `u = q^(-1/2) F(H)`).

At a full corner (`V Vᴴ = 1`), for the mirror shore at the slot `l` of sort `false`:

* `cellSwapR`, `cellSwapR_slot`: the slot permutation exchanging `l` and the slot `l₀` of the cell;
* `cellOrdR`: the ordinary passage of the padding of the mirror shore of the cell through the cell word of a word
  in the wire, on the coordinates of the fine support;
* `cellChainR_hom`, `cellMateR_hom`, `famChainR_hom`, `famMateR_hom`: the chains of the mirror shores of the cell and
  at `l` in the words, and their genuine mates, are those of the split `u^* ι` of the source identification `u`;
* `famLetterPass_twistR`: the chain and its mate at `l` and at the cell are intertwined (`twistChainTHom`,
  `twistMateTHom` along the slot action on the source identification);
* `famPadTwistR`, `famPadJR`, `famPadJR_iso`: the twisted unitary of the padded word `M T Mᵛ`, from the padding at `l`
  to the padding of the mirror shore of the cell;
* `famRight_reduces`: **the ordinary passage of the padding at `l` through a word in the wire reduces to that of
  the padding of the mirror shore of the cell through the cell word of the word**, along the twisted unitary of the
  padded word;
* `famRight_padMap`: the reading of the padded map `f⁺` through the twisted unitaries;
* `famRight_pairReads`: **the cable of two letters of the bent passage of the padding at `l` passes the density of
  the bent state of `f⁺` literally on the range of the conjugate total-zero pair `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ`**, for every
  map whose transport to the cell is actual over the whole bank (`cell_pairReadsRConj` through `pairReads_of_frame`).
-/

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
open SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe (chainMap)
open scoped Kronecker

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

/-- **The slot permutation exchanging a slot `l` of sort `false` with the slot `l₀` of the cell.** -/
def cellSwapR (l : Fin (M.outerFamily.slotCount O.sort false)) : SlotPerm (S.outer.slotCount O.sort) :=
  Function.update (1 : SlotPerm (S.outer.slotCount O.sort)) false (Equiv.swap l l₀)

/-- The right cell swap sends the slot `l` of the false sort to the slot `l₀`. -/
theorem cellSwapR_slot (l : Fin (M.outerFamily.slotCount O.sort false)) :
    slotPerm O.sort (cellSwapR M O l₀ l) (M.outerFamily.slotAt O.sort false l) =
      M.outerFamily.slotAt O.sort false l₀ := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellSwapR]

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
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
local notation "PadcR" =>
  cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

without_info_trees
local notation "CoordF" => SymPlGH.Evaluation.Frames.Coord

without_info_trees
open scoped Notation.Actc

without_info_trees
open scoped Notation.FAct

without_info_trees
open scoped Notation.FHa

without_info_trees
set_option hygiene false in
local notation "src" => M.srcWire O hV hp pR1 pL1

without_info_trees
set_option hygiene false in
local notation "pkgc" => M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l₀)

/-- **The ordinary passage of the padding of the mirror shore of the cell through the cell word of a word in the
wire**, on the coordinates of the fine support of the cut. -/
abbrev cellOrdR (T : List Bool) :
    Passage Coord.dagger (⟨pair.leftSupport⟩ : CoordF) ((PadcR).toPaddingData.padObj ((Corec).wordObj T)) :=
  (PadcR).toPaddingData.ordinaryPassage
    (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).cP

/-- **The chain of the mirror shore of the cell is the chain of the split `u^* ι`** of the source identification `u`
at the slot `l₀`. -/
theorem cellChainR_hom :
    ((Corec).rightPassage false).map.hom =
      chainMap (pkgc).seedData (pkgc).rightData (BimCat.bimMonoidalDagger.adjoint (src) ≫ (pkgc).wireSplit) :=
  (ReadWords.Shores.shoreToWords_chain_hom (Shc) true (Actc)
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)).trans
    (BimCat.shoreDataT_chain (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
      (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
      (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed)

/-- **The genuine mate of the chain of the mirror shore of the cell is that of the split `u^* ι`**, across the cup and
the cap of the genuine dual of the wire. -/
theorem cellMateR_hom :
    ((Corec).rightPassage true).map.hom =
      wireMate (d := BimCat.bimMonoidalDagger)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res M.L1 hV hp pL1).letter.dualEv)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res M.L1 hV hp pL1).letter.dualCoev)
        (chainMap (pkgc).seedData (pkgc).rightData (BimCat.bimMonoidalDagger.adjoint (src) ≫ (pkgc).wireSplit)) :=
  (ReadWords.Shores.shoreToWords_mate_hom (Shc) true (Actc)
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)).trans
    (BimCat.shoreDataT_mate (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
      (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
      (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed)

without_info_trees
variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
variable (l : Fin (M.outerFamily.slotCount O.sort false))

without_info_trees
set_option hygiene false in
local notation "gR" => cellSwapR M O l₀ l

without_info_trees
set_option hygiene false in
local notation "pkgl" => M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l)

without_info_trees
set_option hygiene false in
local notation "TwR" => M.rightSide.twistProbe O hV hp h_vv (cellSwapR M O l₀ l) (M.outerFamily.slotAt O.sort false l)
  (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l)

without_info_trees
set_option hygiene false in
local notation "TwWR" => M.rightSide.twistCutW O hV hp h_vv (cellSwapR M O l₀ l) (M.outerFamily.slotAt O.sort false l)
  (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pR1

without_info_trees
set_option hygiene false in
local notation "TwDR" => M.rightSide.twistCutD O hV hp h_vv (cellSwapR M O l₀ l) (M.outerFamily.slotAt O.sort false l)
  (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR

without_info_trees
set_option hygiene false in
local notation "srcTw" => twistCarrierHom O.res hV hp h_vv (cellSwapR M O l₀ l)
  (M.srcR1_hom.smul (hadamardClassScale (Fin q))) pR1 pL1

without_info_trees
set_option hygiene false in
local notation "hcpil" => M.shore_hcpiR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l)

without_info_trees
set_option hygiene false in
local notation "hcpic" => M.shore_hcpiR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR _

without_info_trees
set_option hygiene false in
local notation "Ql" => M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l)

without_info_trees
set_option hygiene false in
local notation "Qc" => M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l₀)

/-- The chain of the mirror shore at `l`, in the words with the projection letters, is the chain of the split
`u^* ι` of the source identification. -/
theorem famChainR_hom :
    (((Sides) (.inr l)).letterPassage false).map.hom =
      chainMap (pkgl).seedData (pkgl).rightData (BimCat.bimMonoidalDagger.adjoint (src) ≫ (pkgl).wireSplit) :=
  (passageInl_letters_hom ((Fm).toShores.shoreToWords (.inr l) (FAct) ((FHa) (.inr l))).chainPassage).trans
    ((ReadWords.Shores.shoreToWords_chain_hom (Fm).toShores (.inr l) (FAct) ((FHa) (.inr l))).trans
      (BimCat.shoreDataT_chain (pkgl)
        (M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
          (M.outerFamily.sort_slotAt false l)) (src) (M.srcWire_iso O hV hp pR1 pL1)
        (M.srcWire_coiso O hV hp pR1 pL1) (M.shoreSeedR_srcWire O hV hp pR1 pL1) (M.shoreSeed_iso O hV hp pL1)))

/-- The genuine mate of the chain of the mirror shore at `l`, in the words with the projection letters, is that of
the split `u^* ι` of the source identification. -/
theorem famMateR_hom :
    (((Sides) (.inr l)).letterPassage true).map.hom =
      wireMate (d := BimCat.bimMonoidalDagger)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res M.L1 hV hp pL1).letter.dualEv)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res M.L1 hV hp pL1).letter.dualCoev)
        (chainMap (pkgl).seedData (pkgl).rightData (BimCat.bimMonoidalDagger.adjoint (src) ≫ (pkgl).wireSplit)) :=
  (passageInl_letters_hom ((Fm).toShores.shoreToWords (.inr l) (FAct) ((FHa) (.inr l))).matePassage).trans
    ((ReadWords.Shores.shoreToWords_mate_hom (Fm).toShores (.inr l) (FAct) ((FHa) (.inr l))).trans
      (BimCat.shoreDataT_mate (pkgl)
        (M.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv pAR
          (M.outerFamily.sort_slotAt false l)) (src) (M.srcWire_iso O hV hp pR1 pL1)
        (M.srcWire_coiso O hV hp pR1 pL1) (M.shoreSeedR_srcWire O hV hp pR1 pL1) (M.shoreSeed_iso O hV hp pL1)))

set_option maxHeartbeats 300000 in
/-- **The chain and its mate at `l` and at the cell are intertwined** by the twisted unitaries of the probe and of the
letters: the slot action on the source identification carries the split `u^* ι` at `l` to that at `l₀`. -/
theorem famLetterPass_twistR :
    BimCat.LetterPassTwist (Ext) (Corec)
      (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (gR))
      ((Sides) (.inr l)).letterPassage (Corec).rightPassage (TwR).P.u := by
  intro b
  cases b
  · exact BimCat.mat_comm_of_eq
      (famChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (cellChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (M.rightSide.twistChainTHom O hV hp h_vv (gR) (M.outerFamily.slotAt O.sort false l)
        (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (hcpil) (hcpic) (srcTw)).comm
  · exact BimCat.mat_comm_of_eq
      (famMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (cellMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (M.rightSide.twistMateTHom O hV hp h_vv (gR) (M.outerFamily.slotAt O.sort false l)
        (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (hcpil) (hcpic) (srcTw)).comm

/-- **The twisted unitary of the padded word `M T Mᵛ`** from the padding at `l` to the padding of the mirror shore of
the cell. -/
abbrev famPadTwistR (T : List Bool) :=
  (((TwWR).u.tensor
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gR)
      T)).tensor (BimCat.Twisted.dual (TwWR)).u)

/-- **The twisted unitary of the padded word `M T Mᵛ`** as a map of the padded coordinates, from the padding at `l` to
the padding of the mirror shore of the cell. -/
def famPadJR (T : List Bool) :
    ((Pad) (.inr l)).toPaddingData.padObj ((Ext).wordObj T) ⟶ (PadcR).toPaddingData.padObj ((Corec).wordObj T) :=
  Coord.ofMat
    (famPadTwistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T).U

/-- The twisted unitary of the padded word is an isometry of the padded coordinates. -/
theorem famPadJR_iso (T : List Bool) :
    famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T ≫
      Coord.dagger.adjoint
        (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T) =
      𝟙 _ :=
  Coord.hom_ext
    (famPadTwistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T).adj_mul

set_option maxHeartbeats 500000 in
/-- **The ordinary passage of the padding at `l` through a word in the wire reduces to that of the padding of the
mirror shore of the cell through the cell word of the word**, along the twisted unitary of the padded word. -/
theorem famRight_reduces (T : List Bool) :
    Detectors.CarrierReduces
      (((Pad) (.inr l)).toPaddingData.ordinaryPassage ((Ext).cablePassage ((Sides) (.inr l)).letterPassage T)).map
      (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T).map
      (Coord.dagger.adjoint
        (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
          T)) := by
  refine wordPadding_ordinaryPassage_reduces O.res hV hp h_vv (gR) M.DR pDR
    (read₁ := ReadWords.extRead (Act) (Fm).toShores.read) (m₁ := Sum.inl (.M (.inr l)))
    (h₁ := Sum.inl (.Md (.inr l))) (x₁ := Sum.inl (.P (.inr l))) (read₂ := (Shc).read) (m₂ := .M true)
    (h₂ := .Md true) (x₂ := .P true)
    (famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l))
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)).k
    _ _ _ _ _ _ _ _ _ ?_ ?_ _ _ _ _ _ _ _ _ _ ?_ ?_
    (TwDR).u (TwWR).u (TwR).P.u (BimCat.Twisted.dual (TwWR)).u ?_ ?_ ?_
    ((Ext).cablePassage ((Sides) (.inr l)).letterPassage T) ((Corec).cablePassage (Corec).rightPassage T)
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gR)
      T) ?_
  · exact ((Pad) (.inr l)).left_cancel
  · exact ((Pad) (.inr l)).right_cancel
  · exact (PadcR).left_cancel
  · exact (PadcR).right_cancel
  · exact (M.rightSide.twistCutDHost O hV hp h_vv (gR) (M.outerFamily.slotAt O.sort false l)
      (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l)).comm
  · exact (M.rightSide.twistChiPkgs O hV hp h_vv (gR) (M.outerFamily.slotAt O.sort false l)
      (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l) (hcpil) (hcpic) (Ql) (Qc)).comm
  · exact (M.rightSide.twistChiMatePkgs O hV hp h_vv (gR) (M.outerFamily.slotAt O.sort false l)
      (M.outerFamily.slotAt O.sort false l₀) (cellSwapR_slot M O l₀ l) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l) (hcpil) (hcpic) (Ql) (Qc)).comm
  · exact BimCat.cablePassage_twist_core (Ext) (Corec)
      (famWireTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (gR))
      ((Sides) (.inr l)).letterPassage (Corec).rightPassage (TwR).P.u
      (famLetterPass_twistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ l) T

set_option maxHeartbeats 2100000 in
/-- **The padded map of `f` is read through the twisted unitaries** by the padded map of its transport:
`(τ f)⁺ U_T = U_T' f⁺`. -/
theorem famRight_padMap {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T') :
    famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T ≫
        (PadcR).toPaddingData.padMap
          (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
            (gR) f) =
      ((Pad) (.inr l)).toPaddingData.padMap f ≫
        famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T' :=
  Coord.hom_ext (whisker_twist (TwWR).u (BimCat.Twisted.dual (TwWR)).u
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gR)
      T)
    (famWordTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ (gR)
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
/-- **Two letters pass the bent densities at the padding of a mirror shore of the family on the conjugate total-zero
pair** (Lemma 15.16, at the padded passage; Lemma 13.27): for words `T`, `T'` in the wire and a map `f` whose
transport to the cell is actual over the whole bank, the cable of two letters of the bent passage of the ordinary
passages of the padding at `l` passes the density of the bent state of `f⁺` literally on the range of
`P̄_DD = ∑ₓ P_x ⊗ P_xᵀ` of the fine strand `D_R`. -/
theorem famRight_pairReads (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
    {T T' : List Bool} (f : (Ext).wordObj T ⟶ (Ext).wordObj T')
    (hf : baseHom (BimCat.bimMonoidalDagger.adjoint
        (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
          T).padRange.j ≫
      CellWordR.padHom
        (W := cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T)
        (W' := cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          h_vv T')
        (famWireMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
          (gR) f) ≫
      (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        T').padRange.j) ∈ (fullc).actual)
    (x : FineProbeLabel pair.rightSupport pair.leftSupport true ×
      FineProbeLabel pair.rightSupport pair.leftSupport true → ℂ) :
    successiveCablePassage
        (Detectors.PaddingPresentations.bentMat ((Pad) (.inr l))
          (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T) T T')
        (Detectors.PaddingPresentations.bentMat ((Pad) (.inr l))
          (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T) T T') *ᵥ
        vtens ((d.totalZeroPair true).map star *ᵥ x)
          (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))
            (star (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f))
          (star (stateCol (paddedBent ((Pad) (.inr l)).toPaddingData f)))))
        ((d.totalZeroPair true).map star *ᵥ x) := by
  have h := cell_pairReadsRConj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv lxfer d (cellWireWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw h_vv) hf x
  rw [Detectors.stateCol_paddedBent] at h
  exact Detectors.PaddingPresentations.pairReads_of_frame ((Pad) (.inr l))
    (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T)
    (cellOrdR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T')
    (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T)
    (famPadJR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l T')
    (famRight_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T)
    (famRight_reduces M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
      T')
    (conj_mat_of_comm
      (famRight_padMap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
        f)
      (famPadJR_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ l
        T'))
    h

end SymPlGH.Evaluation.Odd.Record
