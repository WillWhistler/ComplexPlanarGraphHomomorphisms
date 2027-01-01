module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellCompare
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellCompareR
public import SymPlGH.Evaluation.Odd.Record.ExchangeShoreCarrier
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# Lemma 15.16 for a lift at a second slot of the sort of the probe, through the ordinary carrier at the cell

Section 15 (the passage of the full P through Y exists, and that of Y through P
exists and is natural for the structure of P by Lemma 15.16; at the p cut both give, the second inverted,
actual ordinary passages `D ⊗ pY → pY ⊗ D`, which agree on every total-zero word on D), on the square
`P ⊗ (P ⊗ 𝟙)` of the probe of the lift `x` at a slot of the cell (the left shore `inl r₀`, the mirror shore
`inr l₀`), for a carrier `A` of a lift at a second slot of the same sort before the cell (Section 15;
Lemma 13.27 for the exchange `g` of the two slots).

The carrier is read at the second position by `ExchSite` (an isometry into the realization word of a lift at the cell
whose range projection is the slot conjugate of the range projection of that lift), the probe by a range `ExchProbe`
for which the Morita factor of the shore and its mate are range-actual, and each passage of the probe through the
carrier by `ExchPass` (its witness at the second position, related to the full member of a passage at the cell with
the exchange erased). The ordinary passages (2) at the padding of `x` reduce to the restricted full-frame padded
passages `c^A` of the witnesses on the range of `E` (`ExchPass.frame_reduces`); these are scaled members of the fine
palette at the range chart with checkerboard block projections, so two of them agree on the total-zero pair as soon
as they pass a common nonzero vector literally (Section 44), and the compressions of the passages of `P ⊗ (P ⊗ 𝟙)` to
`x` agree (`PaddingPresentations.compare_square_of_frame`).

* `famExch_slotExchange`: the slot exchanges beside the words are members of the bank of the cell;
  `famPassage_hom_unitary`: the underlying map of a passage of words of the family is unitary;
* `famStrandL_scaledMem_lift`: a scaled member of the local palette beside the strand `D_L` is a scaled member of the
  fine palette at the lifted currents;
* `famExchPassL`, `famExchBlocksL`, `fam_exch_mem_l`: the restricted full-frame padded passage `c^A` at the second
  position for the left shore, its checkerboard block projections, and its scaled membership at the range chart;
* `fam_exch_isometry_l`, `fam_exch_reduce_l`: an isometry onto the range of `E`, and the reduction of the ordinary passages
  (2) of the padding of the left shore at `r₀` to `c^A`;
* `famExchPairAgreeL`: **two passages with a common literal state agree on the total-zero pair `P_DD`** at the frame;
* `famExchSquareL`: **(Section 44) on the square of the probe of the left shore at `r₀`** for two passages of the probe
  through the carrier at the second position, natural for the product and the unit of the probe and passing a nonzero
  state literally;
* `famStrandR_scaledMem_lift`, `famExchPassR`, `famExchBlocksR`, `fam_exch_mem_r`, `fam_exch_isometry_r`,
  `fam_exch_reduce_r`, `famExchPairAgreeR`, `famExchSquareR`: the same at the mirror shore `inr l₀`, on the conjugate
  total-zero pair of `D_R`.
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
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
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
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (g : SlotPerm (S.outer.slotCount O.sort)) {s₀ : Bool} {i₀ i₁ : Fin (S.outer.slotCount O.sort s₀)}
  (hi₀ : O.n ≤ (S.outer.slotAt O.sort s₀ i₀ : ℕ)) (hi₁ : (S.outer.slotAt O.sort s₀ i₁ : ℕ) < O.n)
  (hg : g = Fine.slotTransposition O.sort s₀ i₀ i₁)

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

without_info_trees
set_option hygiene false in
local notation "EDag" => ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

without_info_trees
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
open scoped RNatCell.Notation.Yc

without_info_trees
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.Lc

without_info_trees
open scoped RNatCell.Notation.Fdc

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hkc

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped Notation.hsdcR

without_info_trees
open scoped RNatCell.Notation.hkR

without_info_trees
open scoped Notation.PL

without_info_trees
open scoped Notation.PR

/-- **The slot exchanges beside the words are members of the bank of the cell** (`bank_slotExchange`, with the
crossings of the outer codes). -/
theorem famExch_slotExchange (u : Word (ShoreCharged ⊕ Bool)) :
    (S.outer.slotExchange O.sort g ⊗ₖ (1 : Matrix (Fine.wordTy Yc u) (Fine.wordTy Yc u) ℂ)) ∈ (Bc).mem u u :=
  (Fdc).bank_slotExchange O.sort (outerCode_cross xfer S.charts S.hL S.hR) g u

without_info_trees
open scoped Notation.hSc

/-- The underlying map of a passage of words of the family is unitary. -/
theorem famPassage_hom_unitary {X A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) X A) :
    c.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c.map.hom ≫ c.map.hom = 𝟙 _ :=
  ⟨congrArg InducedCategory.Hom.hom c.unitary_left, congrArg InducedCategory.Hom.hom c.unitary_right⟩

without_info_trees
open scoped Notation.uP

/-! ### The left shore -/

include h_vv hi₀ hi₁ hg in
/-- **The restricted full-frame padded passage `c^A` of a passage at the second position** at the left shore of the
cell (Lemma 15.16), as a passage of coordinate spaces. -/
abbrev famExchPassL {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (X : ExchPass (Bc) g (rlc) false U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) false g W.rT₀) :
    SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
      (⟨Fine.wordTy Yc ((rlc) (.D false)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
      (⟨K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  Detectors.matPassage (Fine.rangePass (S.outer.framePassage (Fine.wordCar (Pc) ((rlc) (.D false)).base) O.sort)
      (exchPadPass (rlc) false W.rT₀ U.rU X.R') ι)
    (X.unitary (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc) (hsdc)
      (hkc) (hostc).hpA ((uP) c) iso range)

without_info_trees
set_option hygiene false in
local notation "ExL" => famExchPassL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw h_vv c₀ g hi₀ hi₁ hg

/-- **The passage `c^A` at the second position has checkerboard block projections** (Lemma 13.4) at the left shore of
the cell, for a passage natural for the product and the unit of the probe: the product and the unit of `calA = F(D_L)`
are the openings of the coordinate COPY and of the column of ones of `D_L`. -/
theorem famExchBlocksL {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (X : ExchPass (Bc) g (rlc) false U W c.map.hom)
    (hmul : MoritaDict.Rel (MoritaDict.tens c.map.hom c.map.hom) c.map.hom ((Shc).sh false).S.X.mulP
      ((Shc).sh false).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c.map.hom ((Shc).sh false).S.X.unitP
      ((Shc).sh false).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) false g W.rT₀) :
    CheckerboardBlockProjections (Coord.mat ((ExL) U W c X iso range).map) := by
  have hgc := Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic
  have hη := hom_onesCol M.DL M.DL_rowUnit
  have e : (hostc).cA.mul =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (v := .letter (Sum.inr false)) hgc :=
    (letterMul_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp hgc hη pDL
      (passesCarrier_tensor O.res hV hp _ _ pDL pDL)).trans
      (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (a := Sum.inr false) (b := Sum.inr false) (c := Sum.inr false) hgc).symm
  have eu : (hostc).cA.unit =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .empty) (v := .letter (Sum.inr false)) hη :=
    (letterUnit_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp hgc hη pDL
      (passesCarrier_unitC O.res hV hp)).trans
      (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (c := Sum.inr false) hη).symm
  have hjμ := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .letter (Sum.inr false)) hgc (leftFineCopy_mem M xfer conj keep)
  have hjη := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .empty) (v := .letter (Sum.inr false)) hη (leftFineUnit_mem M roots)
  have hj : ((rlc) (.D false)).j = (hostc).k := Category.comp_id _
  have sq := ShoreHost.corner_squares_of_eq (hostc) hj
  exact X.blocks (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc) (hsdc)
    (hkc) (hostc).hpA ((uP) c) hmul hunit
    (hostc).cA.mul sq.1 sq.2.1 (baseHom_mem_of_eq _ e hjμ)
    (fullMember_wordHom (P := Pc) (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
      (v := .letter (Sum.inr false)) (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hgc e
      (baseHom_mem_of_eq _ e hjμ))
    M.DL_magic (hostc).cA.unit sq.2.2 (baseHom_mem_of_eq _ eu hjη)
    (fullMember_wordHom (P := Pc) (u := .empty) (v := .letter (Sum.inr false)) (cell_slotCount_le O)
      (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hη eu (baseHom_mem_of_eq _ eu hjη))
    M.DL_rowUnit iso range

/-- **A scaled member of the local palette from the strand `D_L` followed by a range to the range followed by the
strand is a scaled member of the fine palette** at the lifted currents, with the shore and the chart of the fine
strand (the base word of `D_L` has zero currents). -/
theorem famStrandL_scaledMem_lift (lxfer : LocalToFine D period M.X hl hr) {u : Word (ShoreCharged ⊕ Bool)}
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc u) K ℂ}
    {T : Matrix (K × Fine.wordTy Yc ((rlc) (.D false)).base) (Fine.wordTy Yc ((rlc) (.D false)).base × K) ℂ}
    (hT : T ∈ (Lc).ScaledMem (Fin.append ((Fdc).palShores ((rlc) (.D false)).base) ((Fdc).fullShores O.sort u))
      (Fin.append ((Fdc).fullShores O.sort u) ((Fdc).palShores ((rlc) (.D false)).base))
      (Fin.append ((Fdc).palCurrents ((rlc) (.D false)).base) ((Fdc).fullCurrents O.sort u))
      (Fin.append ((Fdc).fullCurrents O.sort u) ((Fdc).palCurrents ((rlc) (.D false)).base))
      (orderedProductChart ((Fdc).palChart ((rlc) (.D false)).base) ((Fdc).fullChart O.sort u * ι))
      (orderedProductChart ((Fdc).fullChart O.sort u * ι) ((Fdc).palChart ((rlc) (.D false)).base))) :
    T ∈ M.X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore false) ((Fdc).fullShores O.sort u))
      (Fin.append ((Fdc).fullShores O.sort u) (fun _ : Fin 1 => d.F.shore false))
      (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort u i)))
      (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort u i)) 0)
      (orderedProductChart (d.F.chart false) ((Fdc).fullChart O.sort u * ι))
      (orderedProductChart ((Fdc).fullChart O.sort u * ι) (d.F.chart false)) := by
  have hX := lxfer.scaledMem_lift hT
  have probe : (fun i => liftCurrent (Lc) hl hr ((Fdc).palCurrents ((rlc) (.D false)).base i)) = 0 := by
    funext i
    show liftCurrent (Lc) hl hr (currents (leftHostAL M).word i) = 0
    rw [leftHostAL_currents M]
    exact liftCurrent_zero _ _ _
  rw [liftCurrent_append (Lc) hl hr ((Fdc).palCurrents ((rlc) (.D false)).base) ((Fdc).fullCurrents O.sort u),
    liftCurrent_append (Lc) hl hr ((Fdc).fullCurrents O.sort u) ((Fdc).palCurrents ((rlc) (.D false)).base),
    probe] at hX
  rw [show d.F.shore false = false from congrFun d.shore false, d.chartL]
  exact hX

/-- **The passage `c^A` at the second position is a scaled member of the fine palette** from the strand `D_L` followed
by the range of `E` to the range followed by the strand, at the lifted currents and the range chart `J ι`. -/
theorem fam_exch_mem_l (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (X : ExchPass (Bc) g (rlc) false U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) false g W.rT₀) :
    Coord.mat ((ExL) U W c X iso range).map ∈
      M.X.palette.ScaledMem
        (Fin.append (fun _ : Fin 1 => d.F.shore false)
          ((Fdc).fullShores O.sort (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base)))
        (Fin.append
          ((Fdc).fullShores O.sort (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base))
          (fun _ : Fin 1 => d.F.shore false))
        (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort
          (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) i)))
        (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort
          (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) i)) 0)
        (orderedProductChart (d.F.chart false) ((Fdc).fullChart O.sort
          (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) * ι))
        (orderedProductChart ((Fdc).fullChart O.sort
          (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) * ι) (d.F.chart false)) := by
  exact famStrandL_scaledMem_lift M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw lxfer
    (exchCarrier_scaledMem (Fdc) O.sort (fun h => local_adjoint C conj keep h)
      (fun a s => ResiduePalette.scaledMem_of_mem (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M))
        (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots a s)) ((rlc) (.D false)).base
      (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) X.mem
      (exchPadRange_mem (rlc) false g W.rT₀ (hSc)) range)

include h_vv hi₀ hi₁ hg in
/-- **An isometry onto the range of the member `E`** of the padded carrier `M Y_b H` at the left shore of the cell. -/
theorem fam_exch_isometry_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (W : ExchSite (Bc) g ((EReal) A)) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) (Fin k) ℂ), ιᴴ * ι = 1 ∧ ι * ιᴴ = exchPadRange (rlc) false g W.rT₀ :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (ExchSite.padRange_adjoint (rlc) false (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg
      (hSc) W)
    (ExchSite.padRange_idem (rlc) false (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg
      (hSc) W)

set_option maxHeartbeats 250000 in
/-- **The ordinary passages of the padding of the left shore at `r₀` reduce to the restricted full-frame padded
passages `c^A` at the second position** (`ExchPass.frame_reduces`), along the adjoint of `J_T = ιᴴ J_w jZ`. -/
theorem fam_exch_reduce_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (X : ExchPass (Bc) g (rlc) false U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) false g W.rT₀) :
    Detectors.CarrierReduces (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage c).map ((ExL) U W c X iso range).map
      (Coord.dagger.adjoint (Coord.ofMat (X := ((Pad) (.inl r₀)).toPaddingData.padObj A) (Y := ⟨K⟩)
        (ιᴴ * (Fine.wordFrameIncl O.res hV hp (Pc) (passc)
          (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base) ((rlc) (.Md false)).base) *
          BimCat.mat ((((rlc) (.M false)).j ⊗ₘ W.jY) ⊗ₘ ((rlc) (.Md false)).j))))) := by
  have hι : ((rlc) (.D false)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) ((rlc) (.D false)).base).hom =
      (hostc).k := by
    change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact X.frame_reduces (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc) (hsdc)
    (hkc) (hostc).hpA ((uP) c) (hostc).k hι
    (hostc).kiso (hostc).krange (hostc).hpA iso range (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage c)
    (fam_cell_pad_read_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hw c₀ c)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PDDL" =>
  @id (Matrix (Fine.wordTy Yc ((rlc) (.D false)).base × Fine.wordTy Yc ((rlc) (.D false)).base)
    (Fine.wordTy Yc ((rlc) (.D false)).base × Fine.wordTy Yc ((rlc) (.D false)).base) ℂ) (d.totalZeroPair false)

/-- **Two passages at the second position with a common literal state agree on the total-zero pair at the frame**
(Lemma 15.16 at `P_DD` of `D_L`, `FineCodeData.pairAgree_of_scaled`): the compressions `(1 ⊗ P_DD) (c^A ⊛ c^A)
(P_DD ⊗ 1)` of the cables of their restricted full-frame padded passages are equal. -/
theorem famExchPairAgreeL (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (X₁ : ExchPass (Bc) g (rlc) false U W c₁.map.hom) (X₂ : ExchPass (Bc) g (rlc) false U W c₂.map.hom)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens c₁.map.hom c₁.map.hom) c₁.map.hom ((Shc).sh false).S.X.mulP
      ((Shc).sh false).S.X.mulP)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c₁.map.hom ((Shc).sh false).S.X.unitP
      ((Shc).sh false).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens c₂.map.hom c₂.map.hom) c₂.map.hom ((Shc).sh false).S.X.mulP
      ((Shc).sh false).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c₂.map.hom ((Shc).sh false).S.X.unitP
      ((Shc).sh false).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M false)).base W.rT₀.base)
      ((rlc) (.Md false)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) false g W.rT₀) {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat ((ExL) U W c₁ X₁ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat ((ExL) U W c₂ X₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (PDDL)) *
        successiveCablePassage (Coord.mat ((ExL) U W c₁ X₁ iso range).map)
          (Coord.mat ((ExL) U W c₁ X₁ iso range).map) * ((PDDL) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (PDDL)) *
        successiveCablePassage (Coord.mat ((ExL) U W c₂ X₂ iso range).map)
          (Coord.mat ((ExL) U W c₂ X₂ iso range).map) * ((PDDL) ⊗ₖ (1 : Matrix K K ℂ)) := by
  have hJ := rangeChart_isometry (Fd := Fdc)
    (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) W.rT₀) ((rlc) (.Md false))) iso
  exact d.pairAgree_compress false (d.pairAgree_of_scaled false _ _
    (famExchBlocksL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₁ X₁ hmul₁ hunit₁ iso range)
    (famExchBlocksL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₂ X₂ hmul₂ hunit₂ iso range) hJ
    (lxfer.mem_lift (exchRange_wire (Fdc) O.sort (exchPadRange_mem (rlc) false g W.rT₀ (hSc)) range))
    (fam_exch_mem_l M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg lxfer U W c₁ X₁ iso range)
    (fam_exch_mem_l M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg lxfer U W c₂ X₂ iso range) hyK h₁ h₂)

include h_vv hi₀ hi₁ hg in
/-- **(Section 15) on the square of the probe of the left shore at the slot `r₀` for a carrier at the second position**
(Section 15): two passages of the probe through the carrier, with their witnesses at the second position, natural
for the product and the unit of the probe and passing a nonzero state literally, have equal compressions of their
passages of `P ⊗ (P ⊗ 𝟙)` to the total-zero lift at `r₀`. -/
theorem famExchSquareL (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) false) (W : ExchSite (Bc) g ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (yA : 𝟙_ _ ⟶ A) (hyA : yA ≠ 0) (tr₁ : c₁.Transparent yA) (tr₂ : c₂.Transparent yA)
    (X₁ : ExchPass (Bc) g (rlc) false U W c₁.map.hom) (X₂ : ExchPass (Bc) g (rlc) false U W c₂.map.hom)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens c₁.map c₁.map) c₁.map ((Sides) (.inl r₀)).probe.mul
      ((Sides) (.inl r₀)).probe.mul)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict A) c₁.map ((Sides) (.inl r₀)).probe.unit
      ((Sides) (.inl r₀)).probe.unit)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens c₂.map c₂.map) c₂.map ((Sides) (.inl r₀)).probe.mul
      ((Sides) (.inl r₀)).probe.mul)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict A) c₂.map ((Sides) (.inl r₀)).probe.unit
      ((Sides) (.inl r₀)).probe.unit) :
    (((Lift) (.inl r₀)).incl ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage c₁).map ≫
        (A ◁ (EDag).adjoint ((Lift) (.inl r₀)).incl) =
      (((Lift) (.inl r₀)).incl ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage c₂).map ≫
        (A ◁ (EDag).adjoint ((Lift) (.inl r₀)).incl) := by
  refine (fam_exch_isometry_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv g hi₀ hi₁ hg W).elim fun K hK => hK.elim fun ι hι => ?_
  exact Detectors.PaddingPresentations.compare_square_of_frame ((Pad) (.inl r₀))
    (famLeft_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀)
    ((Lift) (.inl r₀)).incl ((Lift) (.inl r₀)).incl_iso
    (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famLift_hL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀)
    (famLift_hR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) c₁ c₂ yA tr₁ tr₂ _
    (fam_cell_flip_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀)
    (fam_cell_pad_ne_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ yA hyA)
    _ (ExchSite.restrictFrame_isometry (rlc) false (hSc) W hι.2) _ _
    (fam_exch_reduce_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₁ X₁ hι.1 hι.2)
    (fam_exch_reduce_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₂ X₂ hι.1 hι.2)
    (fun _ hyZ hp₁ hp₂ => famExchPairAgreeL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw h_vv c₀ g hi₀ hi₁ hg lxfer U W c₁ c₂ X₁ X₂
      (fam_cell_mul_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map hmul₁)
      (fam_cell_unit_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map
        hunit₁)
      (fam_cell_mul_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map hmul₂)
      (fam_cell_unit_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map
        hunit₂) hι.1 hι.2 hyZ hp₁ hp₂)

/-! ### The mirror shore -/

include h_vv hi₀ hi₁ hg in
/-- **The restricted full-frame padded passage `c^A` of a passage at the second position** at the mirror shore of the
cell (Lemma 15.16), as a passage of coordinate spaces. -/
abbrev famExchPassR {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (X : ExchPass (Bc) g (rlc) true U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) true g W.rT₀) :
    SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
      (⟨Fine.wordTy Yc ((rlc) (.D true)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
      (⟨K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  Detectors.matPassage (Fine.rangePass (S.outer.framePassage (Fine.wordCar (Pc) ((rlc) (.D true)).base) O.sort)
      (exchPadPass (rlc) true W.rT₀ U.rU X.R') ι)
    (X.unitary (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc)
      (hsdcR) (hkR) (hostR).hpA ((uP) c) iso range)

without_info_trees
set_option hygiene false in
local notation "ExR" => famExchPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw h_vv c₀ g hi₀ hi₁ hg

/-- **The passage `c^A` at the second position has checkerboard block projections** (Lemma 13.4) at the mirror shore
of the cell, with the COPY and the column of ones of `D_R`. -/
theorem famExchBlocksR {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (X : ExchPass (Bc) g (rlc) true U W c.map.hom)
    (hmul : MoritaDict.Rel (MoritaDict.tens c.map.hom c.map.hom) c.map.hom ((Shc).sh true).S.X.mulP
      ((Shc).sh true).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c.map.hom ((Shc).sh true).S.X.unitP
      ((Shc).sh true).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) true g W.rT₀) :
    CheckerboardBlockProjections (Coord.mat ((ExR) U W c X iso range).map) := by
  have hgc := Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic
  have hη := hom_onesCol M.DR M.DR_rowUnit
  have e : (hostR).cA.mul =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (v := .letter (Sum.inr true)) hgc :=
    (letterMul_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp hgc hη pDR
      (passesCarrier_tensor O.res hV hp _ _ pDR pDR)).trans
      (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) hgc).symm
  have eu : (hostR).cA.unit =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .empty) (v := .letter (Sum.inr true)) hη :=
    (letterUnit_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp hgc hη pDR
      (passesCarrier_unitC O.res hV hp)).trans
      (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (c := Sum.inr true) hη).symm
  have hjμ := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .letter (Sum.inr true)) hgc (rightFineCopy_mem M xfer conj keep)
  have hjη := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .empty) (v := .letter (Sum.inr true)) hη (rightFineUnit_mem M roots)
  have hj : ((rlc) (.D true)).j = (hostR).k := Category.comp_id _
  have sq := ShoreHost.corner_squares_of_eq (hostR) hj
  exact X.blocks (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc)
    (hsdcR) (hkR) (hostR).hpA ((uP) c) hmul hunit
    (hostR).cA.mul sq.1 sq.2.1 (baseHom_mem_of_eq _ e hjμ)
    (fullMember_wordHom (P := Pc) (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
      (v := .letter (Sum.inr true)) (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hgc e
      (baseHom_mem_of_eq _ e hjμ))
    M.DR_magic (hostR).cA.unit sq.2.2 (baseHom_mem_of_eq _ eu hjη)
    (fullMember_wordHom (P := Pc) (u := .empty) (v := .letter (Sum.inr true)) (cell_slotCount_le O)
      (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hη eu (baseHom_mem_of_eq _ eu hjη))
    M.DR_rowUnit iso range

/-- **A scaled member of the local palette from the strand `D_R` followed by a range to the range followed by the
strand is a scaled member of the fine palette** at the lifted currents, with the shore and the chart of the fine
strand (the base word of `D_R` has zero currents). -/
theorem famStrandR_scaledMem_lift (lxfer : LocalToFine D period M.X hl hr) {u : Word (ShoreCharged ⊕ Bool)}
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc u) K ℂ}
    {T : Matrix (K × Fine.wordTy Yc ((rlc) (.D true)).base) (Fine.wordTy Yc ((rlc) (.D true)).base × K) ℂ}
    (hT : T ∈ (Lc).ScaledMem (Fin.append ((Fdc).palShores ((rlc) (.D true)).base) ((Fdc).fullShores O.sort u))
      (Fin.append ((Fdc).fullShores O.sort u) ((Fdc).palShores ((rlc) (.D true)).base))
      (Fin.append ((Fdc).palCurrents ((rlc) (.D true)).base) ((Fdc).fullCurrents O.sort u))
      (Fin.append ((Fdc).fullCurrents O.sort u) ((Fdc).palCurrents ((rlc) (.D true)).base))
      (orderedProductChart ((Fdc).palChart ((rlc) (.D true)).base) ((Fdc).fullChart O.sort u * ι))
      (orderedProductChart ((Fdc).fullChart O.sort u * ι) ((Fdc).palChart ((rlc) (.D true)).base))) :
    T ∈ M.X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore true) ((Fdc).fullShores O.sort u))
      (Fin.append ((Fdc).fullShores O.sort u) (fun _ : Fin 1 => d.F.shore true))
      (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort u i)))
      (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort u i)) 0)
      (orderedProductChart (d.F.chart true) ((Fdc).fullChart O.sort u * ι))
      (orderedProductChart ((Fdc).fullChart O.sort u * ι) (d.F.chart true)) := by
  have hX := lxfer.scaledMem_lift hT
  have probe : (fun i => liftCurrent (Lc) hl hr ((Fdc).palCurrents ((rlc) (.D true)).base i)) = 0 := by
    funext i
    show liftCurrent (Lc) hl hr (currents (rightHostAR M).word i) = 0
    rw [rightHostAR_currents M]
    exact liftCurrent_zero _ _ _
  rw [liftCurrent_append (Lc) hl hr ((Fdc).palCurrents ((rlc) (.D true)).base) ((Fdc).fullCurrents O.sort u),
    liftCurrent_append (Lc) hl hr ((Fdc).fullCurrents O.sort u) ((Fdc).palCurrents ((rlc) (.D true)).base),
    probe] at hX
  rw [show d.F.shore true = true from congrFun d.shore true, d.chartR]
  exact hX

/-- **The passage `c^A` at the second position is a scaled member of the fine palette** at the mirror shore, from the
strand `D_R` followed by the range of `E` to the range followed by the strand, at the lifted currents and the range
chart `J ι`. -/
theorem fam_exch_mem_r (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (X : ExchPass (Bc) g (rlc) true U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) true g W.rT₀) :
    Coord.mat ((ExR) U W c X iso range).map ∈
      M.X.palette.ScaledMem
        (Fin.append (fun _ : Fin 1 => d.F.shore true)
          ((Fdc).fullShores O.sort (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base)))
        (Fin.append
          ((Fdc).fullShores O.sort (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base))
          (fun _ : Fin 1 => d.F.shore true))
        (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort
          (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) i)))
        (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort
          (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) i)) 0)
        (orderedProductChart (d.F.chart true) ((Fdc).fullChart O.sort
          (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) * ι))
        (orderedProductChart ((Fdc).fullChart O.sort
          (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) * ι) (d.F.chart true)) := by
  exact famStrandR_scaledMem_lift M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw lxfer
    (exchCarrier_scaledMem (Fdc) O.sort (fun h => local_adjoint C conj keep h)
      (fun a s => ResiduePalette.scaledMem_of_mem (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M))
        (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots a s)) ((rlc) (.D true)).base
      (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) X.mem
      (exchPadRange_mem (rlc) true g W.rT₀ (hSc)) range)

include h_vv hi₀ hi₁ hg in
/-- **An isometry onto the range of the member `E`** of the padded carrier `M Y_b H` at the mirror shore of the
cell. -/
theorem fam_exch_isometry_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (W : ExchSite (Bc) g ((EReal) A)) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) (Fin k) ℂ), ιᴴ * ι = 1 ∧ ι * ιᴴ = exchPadRange (rlc) true g W.rT₀ :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (ExchSite.padRange_adjoint (rlc) true (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg
      (hSc) W)
    (ExchSite.padRange_idem (rlc) true (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg
      (hSc) W)

set_option maxHeartbeats 350000 in
/-- **The ordinary passages of the padding of the mirror shore at `l₀` reduce to the restricted full-frame padded
passages `c^A` at the second position** (`ExchPass.frame_reduces`). -/
theorem fam_exch_reduce_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (X : ExchPass (Bc) g (rlc) true U W c.map.hom) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) true g W.rT₀) :
    Detectors.CarrierReduces (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage c).map ((ExR) U W c X iso range).map
      (Coord.dagger.adjoint (Coord.ofMat (X := ((Pad) (.inr l₀)).toPaddingData.padObj A) (Y := ⟨K⟩)
        (ιᴴ * (Fine.wordFrameIncl O.res hV hp (Pc) (passc)
          (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base) ((rlc) (.Md true)).base) *
          BimCat.mat ((((rlc) (.M true)).j ⊗ₘ W.jY) ⊗ₘ ((rlc) (.Md true)).j))))) := by
  have hι : ((rlc) (.D true)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) ((rlc) (.D true)).base).hom =
      (hostR).k := by
    change (((hostR).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact X.frame_reduces (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hi₀ hi₁ hg (hSc) (hsdcR)
    (hkR) (hostR).hpA ((uP) c) (hostR).k hι
    (hostR).kiso (hostR).krange (hostR).hpA iso range (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage c)
    (fam_cell_pad_read_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ c)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PDDR" =>
  @id (Matrix (Fine.wordTy Yc ((rlc) (.D true)).base × Fine.wordTy Yc ((rlc) (.D true)).base)
    (Fine.wordTy Yc ((rlc) (.D true)).base × Fine.wordTy Yc ((rlc) (.D true)).base) ℂ)
    ((d.totalZeroPair true).map star)

/-- **Two passages at the second position with a common literal state agree on the conjugate total-zero pair at the
frame** at the mirror shore (Lemma 15.16 at `P̄_DD` of `D_R`, `FineCodeData.pairAgreeConj_of_scaled`). -/
theorem famExchPairAgreeR (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (X₁ : ExchPass (Bc) g (rlc) true U W c₁.map.hom) (X₂ : ExchPass (Bc) g (rlc) true U W c₂.map.hom)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens c₁.map.hom c₁.map.hom) c₁.map.hom ((Shc).sh true).S.X.mulP
      ((Shc).sh true).S.X.mulP)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c₁.map.hom ((Shc).sh true).S.X.unitP
      ((Shc).sh true).S.X.unitP)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens c₂.map.hom c₂.map.hom) c₂.map.hom ((Shc).sh true).S.X.mulP
      ((Shc).sh true).S.X.mulP)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) c₂.map.hom ((Shc).sh true).S.X.unitP
      ((Shc).sh true).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (.tensor (.tensor ((rlc) (.M true)).base W.rT₀.base)
      ((rlc) (.Md true)).base)) K ℂ}
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = exchPadRange (rlc) true g W.rT₀) {yK : K → ℂ} (hyK : yK ≠ 0)
    (h₁ : ∀ v, Coord.mat ((ExR) U W c₁ X₁ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v)
    (h₂ : ∀ v, Coord.mat ((ExR) U W c₂ X₂ iso range).map *ᵥ Detectors.vtens v yK = Detectors.vtens yK v) :
    ((1 : Matrix K K ℂ) ⊗ₖ (PDDR)) *
        successiveCablePassage (Coord.mat ((ExR) U W c₁ X₁ iso range).map)
          (Coord.mat ((ExR) U W c₁ X₁ iso range).map) * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ)) =
      ((1 : Matrix K K ℂ) ⊗ₖ (PDDR)) *
        successiveCablePassage (Coord.mat ((ExR) U W c₂ X₂ iso range).map)
          (Coord.mat ((ExR) U W c₂ X₂ iso range).map) * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ)) := by
  have hJ := rangeChart_isometry (Fd := Fdc)
    (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) W.rT₀) ((rlc) (.Md true))) iso
  have h := d.pairAgreeConj_of_scaled true _ _
    (famExchBlocksR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₁ X₁ hmul₁ hunit₁ iso range)
    (famExchBlocksR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₂ X₂ hmul₂ hunit₂ iso range) hJ
    (lxfer.mem_lift (exchRange_wire (Fdc) O.sort (exchPadRange_mem (rlc) true g W.rT₀ (hSc)) range))
    (fam_exch_mem_r M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg lxfer U W c₁ X₁ iso range)
    (fam_exch_mem_r M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg lxfer U W c₂ X₂ iso range) hyK h₁ h₂
  exact congrArg (· * ((PDDR) ⊗ₖ (1 : Matrix K K ℂ))) h

include h_vv hi₀ hi₁ hg in
/-- **(Section 15) on the square of the probe of the mirror shore at the slot `l₀` for a carrier at the second
position** (Lemma 15.16 at the conjugate total-zero pair, (c)): the mirror of `famExchSquareL`. -/
theorem famExchSquareR (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (U : ExchProbe (Bc) (rlc) true) (W : ExchSite (Bc) g ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (yA : 𝟙_ _ ⟶ A) (hyA : yA ≠ 0) (tr₁ : c₁.Transparent yA) (tr₂ : c₂.Transparent yA)
    (X₁ : ExchPass (Bc) g (rlc) true U W c₁.map.hom) (X₂ : ExchPass (Bc) g (rlc) true U W c₂.map.hom)
    (hmul₁ : MoritaDict.Rel (MoritaDict.tens c₁.map c₁.map) c₁.map ((Sides) (.inr l₀)).probe.mul
      ((Sides) (.inr l₀)).probe.mul)
    (hunit₁ : MoritaDict.Rel (MoritaDict.unitDict A) c₁.map ((Sides) (.inr l₀)).probe.unit
      ((Sides) (.inr l₀)).probe.unit)
    (hmul₂ : MoritaDict.Rel (MoritaDict.tens c₂.map c₂.map) c₂.map ((Sides) (.inr l₀)).probe.mul
      ((Sides) (.inr l₀)).probe.mul)
    (hunit₂ : MoritaDict.Rel (MoritaDict.unitDict A) c₂.map ((Sides) (.inr l₀)).probe.unit
      ((Sides) (.inr l₀)).probe.unit) :
    (((Lift) (.inr l₀)).incl ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage c₁).map ≫
        (A ◁ (EDag).adjoint ((Lift) (.inr l₀)).incl) =
      (((Lift) (.inr l₀)).incl ▷ A) ≫ (Detectors.PaddingPresentations.squarePassage c₂).map ≫
        (A ◁ (EDag).adjoint ((Lift) (.inr l₀)).incl) := by
  refine (fam_exch_isometry_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv g hi₀ hi₁ hg W).elim fun K hK => hK.elim fun ι hι => ?_
  exact Detectors.PaddingPresentations.compare_square_of_frame ((Pad) (.inr l₀))
    (famRight_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀)
    ((Lift) (.inr l₀)).incl ((Lift) (.inr l₀)).incl_iso
    (famU M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famU_iso M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famLift_hL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀)
    (famLift_hR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀)
    (famU_proj M d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) c₁ c₂ yA tr₁ tr₂ _
    (fam_cell_flip_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀)
    (fam_cell_pad_ne_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ yA hyA)
    _ (ExchSite.restrictFrame_isometry (rlc) true (hSc) W hι.2) _ _
    (fam_exch_reduce_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₁ X₁ hι.1 hι.2)
    (fam_exch_reduce_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      hi₀ hi₁ hg U W c₂ X₂ hι.1 hι.2)
    (fun _ hyZ hp₁ hp₂ => famExchPairAgreeR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw h_vv c₀ g hi₀ hi₁ hg lxfer U W c₁ c₂ X₁ X₂
      (fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map hmul₁)
      (fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map
        hunit₁)
      (fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map hmul₂)
      (fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map
        hunit₂) hι.1 hι.2 hyZ hp₁ hp₂)

end SymPlGH.Evaluation.Odd.Record
