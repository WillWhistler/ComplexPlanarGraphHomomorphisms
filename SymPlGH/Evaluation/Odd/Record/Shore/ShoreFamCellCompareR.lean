module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Record.PaddedFramePair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairAgree
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Lemma 15.16 for the total-zero lifts at the mirror slot of the cell, through the frame of the cell

Lemma 15.16, on the square `P ⊗ (P ⊗ 𝟙)` of
the probe of the lift `x` at the mirror shore `inr l₀` of the cell: the mirror of `famCellCompareL`, with the conjugate
total-zero pair of `D_R` (`cellCarrierPassR_pairAgreeConj`).

* `fam_cell_pad_read_r`, `fam_cell_reduce_r`: the ordinary passages of the padding of the mirror shore at `l₀` read the
  padded square, and reduce to the restricted full-frame padded passages of the mirror shore of the cell;
* `fam_cell_mul_rel_r`, `fam_cell_unit_rel_r`: the product and unit relations of a passage of the probe, read at the probe of
  the mirror shore of the cell;
* `fam_cell_flip_r`, `fam_cell_pad_ne_r`: the padded unit state is passed literally through the unit, and the padding of a
  nonzero state is nonzero at it;
* `fam_cell_isometry_r`, `famCellSquareR`: an isometry onto the range of the padded carrier, and the equality of the
  compressions of the squares of two passages of the probe from their conjugate agreement at the frame of the cell;
* `famCellCompareR`: **(Section 44) on the powers for the probe of the mirror shore at `l₀`**, indexed by a shore `k`
  equal to the slot `l₀`.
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

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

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
open scoped Notation.FReal

without_info_trees
open scoped Notation.Real_2

without_info_trees
open scoped Notation.Ru

without_info_trees
open scoped Notation.URet_2

without_info_trees
set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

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
open scoped Notation.rPL

without_info_trees
open scoped Notation.rPR

without_info_trees
open scoped Notation.Fix

without_info_trees
open scoped Notation.Hut

without_info_trees
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
open scoped RNatCell.Notation.Yc

without_info_trees
open scoped RNatCell.Notation.Bc_2


without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped Notation.hsdcR

without_info_trees
open scoped RNatCell.Notation.hacR

without_info_trees
open scoped RNatCell.Notation.hunitR

without_info_trees
open scoped RNatCell.Notation.hkR

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc


without_info_trees
set_option hygiene false in
local notation "shR" => (Fm).toShores.sh (.inr l₀)

without_info_trees
open scoped Notation.hsdR


without_info_trees
set_option hygiene false in
local notation "Fam" => Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
  (Fix) (Hut)


without_info_trees
open scoped Notation.PR

without_info_trees
set_option hygiene false in
local notation "RdR" => fun (A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)) =>
  ((Fm).toShores.read (.M (.inr l₀)) ⊗ (EReal) A) ⊗ (Fm).toShores.read (.Md (.inr l₀))

/-- **The ordinary passages of the padding of the mirror shore at `l₀` read the padded square** of every passage
of the probe (`wordPadding_readSq` at the padding of the family). -/
theorem fam_cell_pad_read_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A) :
    Coord.mat (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage c).map =
      Fine.presentCutRight O.res hV hp ((Cut) (.inr l₀)) ((RdR) A) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀)) *
        Fine.balMat (show (shR).S.X.DF.obj ⊗ (RdR) A ⟶ (RdR) A ⊗ (shR).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (shR).S.X.chiL
            (Chains.evMate (A := (shR).S.A) (shR).S.X.chiL) c.map.hom) *
        (Fine.presentCut O.res hV hp ((Cut) (.inr l₀)) ((RdR) A) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀)))ᴴ :=
  wordPadding_readSq O.res hV hp ((Cut) (.inr l₀)) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀))
    (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inr l₀)))
    (h := Sum.inl (.Md (.inr l₀))) (x := Sum.inl (.P (.inr l₀))) (shR).S.X.chiL (shR).S.X.chiL_unitary
    (Chains.evMate (shR).S.X.chiL) (Chains.evMate_chi_unitary (shR).S.X (hsdR) (shR).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (shR).S.M_supp
    (Chains.unitRight_Md (hsdR) (shR).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e) c.map

set_option maxHeartbeats 350000 in
/-- **The ordinary passages of the padding of the mirror shore at `l₀` reduce to the restricted full-frame padded
passages `c^A` of the mirror shore of the cell** (`Shores.frame_reduces`). -/
theorem fam_cell_reduce_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A)) (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A)
    (hc : RangeActual (actc) (rangeTensor _ ((rlc) (.P true)) rT) (rangeTensor _ rT ((rlc) (.P true))) c.map.hom)
    (ur : c.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c.map.hom ≫ c.map.hom = 𝟙 _)
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT)
      ((rlc) (.Md true))).base) K ℂ}
    (isoE : ιEᴴ * ιE = 1)
    (rangeE : ιE * ιEᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT) ((rlc) (.Md true)))) :
    Detectors.CarrierReduces (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage c).map
      (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        _ hc ur isoE rangeE).map
      (Coord.dagger.adjoint (Coord.ofMat (X := ((Pad) (.inr l₀)).toPaddingData.padObj A) (Y := ⟨K⟩)
        (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT) ((rlc) (.Md true)))))) := by
  have hι : ((rlc) (.D true)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) ((rlc) (.D true)).base).hom =
      (hostR).k := by
    change (((hostR).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact (Shc).frame_reduces (rlc) true (hacR) (hunitR) (hsdcR) rT _ hc (hostR).k hι (hostR).kiso
    (hostR).krange (hostR).hpA (hkR) (hostR).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ur isoE
    rangeE (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage c)
    (fam_cell_pad_read_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ c)

/-- The product relation of a passage of the probe of the mirror shore at `l₀`, read at the probe of the cell. -/
theorem fam_cell_mul_rel_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (F : (PR) ⊗ A ⟶ A ⊗ (PR))
    (h : MoritaDict.Rel (MoritaDict.tens F F) F ((Sides) (.inr l₀)).probe.mul ((Sides) (.inr l₀)).probe.mul) :
    MoritaDict.Rel (MoritaDict.tens F.hom F.hom) F.hom ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP := by
  change MoritaDict.Rel _ _ (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inr l₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inr l₀)))).mul
    (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inr l₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inr l₀)))).mul at h
  simp only [(Fm).toShores.frobeniusInl_mul (Act) (.inr l₀)] at h
  exact congrArg InducedCategory.Hom.hom h

/-- The unit relation of a passage of the probe of the mirror shore at `l₀`, read at the probe of the cell. -/
theorem fam_cell_unit_rel_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (F : (PR) ⊗ A ⟶ A ⊗ (PR))
    (h : MoritaDict.Rel (MoritaDict.unitDict A) F ((Sides) (.inr l₀)).probe.unit ((Sides) (.inr l₀)).probe.unit) :
    MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) F.hom ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP := by
  change MoritaDict.Rel _ _ (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inr l₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inr l₀)))).unit
    (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inr l₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inr l₀)))).unit at h
  simp only [(Fm).toShores.frobeniusInl_unit (Act) (.inr l₀)] at h
  exact congrArg InducedCategory.Hom.hom h

include h_vv in
/-- **An isometry onto the range of the member `E_T`** of the padded carrier `M T Mᵛ` at the mirror shore of the
cell. -/
theorem fam_cell_isometry_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A)) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT)
      ((rlc) (.Md true))).base) (Fin k) ℂ),
      ιᴴ * ι = 1 ∧
        ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT) ((rlc) (.Md true))) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (padRangeMember_conjTranspose (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)
    (padRangeMember_mul_self (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)

without_info_trees
set_option hygiene false in
local notation "U0R" => BimCat.mat ((shR).S.A.unit ≫
    ((ρ_ (ReadWords.extRead (Act) (Fm).toShores.read (Sum.inl (.M (.inr l₀))))).inv ▷
      ReadWords.extRead (Act) (Fm).toShores.read (Sum.inl (.Md (.inr l₀))))) *ᵥ
  (BimCat.mat (shR).S.G.p *ᵥ (cornerRefFrobenius hV).coordV 1)

/-- **The ordinary passage of the padding of the mirror shore at `l₀` through the unit passes the padded unit
state literally** (`wordPadding_flipUnit_of_pass`). -/
theorem fam_cell_flip_r (xv : ((Pad) (.inr l₀)).toPaddingData.Xo.ι → ℂ) :
    Coord.mat (((Pad) (.inr l₀)).toPaddingData.ordinaryPassage (Passage.throughUnit _)).map *ᵥ
        (fun p => xv p.1 * (U0R) p.2) = fun p => (U0R) p.1 * xv p.2 :=
  Fine.wordPadding_flipUnit_of_pass O.res hV hp ((Cut) (.inr l₀)) ((CutPass) (.inr l₀))
    ((Cutι) (.inr l₀)) (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inr l₀)))
    (h := Sum.inl (.Md (.inr l₀))) (x := Sum.inl (.P (.inr l₀))) (shR).S.X.chiL (shR).S.X.chiL_unitary
    (Chains.evMate (shR).S.X.chiL) (Chains.evMate_chi_unitary (shR).S.X (hsdR) (shR).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (shR).S.M_supp
    (Chains.unitRight_Md (hsdR) (shR).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e)
    (shR).S.A.unit (Chains.unit_pass_chiL (shR).S.X (hsdR) (shR).S.he) (shR).S.G.p_idem xv

/-- **The padding of the mirror shore at `l₀` of a nonzero state is nonzero at the padded unit state**
(`wordPadding_padMap_ne_zero`). -/
theorem fam_cell_pad_ne_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (yA : 𝟙_ _ ⟶ A)
    (hyA : yA ≠ 0) : Coord.mat (((Pad) (.inr l₀)).toPaddingData.padMap yA) *ᵥ (U0R) ≠ 0 :=
  Fine.wordPadding_padMap_ne_zero O.res hV hp ((Cut) (.inr l₀)) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀))
    (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inr l₀)))
    (h := Sum.inl (.Md (.inr l₀))) (x := Sum.inl (.P (.inr l₀))) (shR).S.X.chiL (shR).S.X.chiL_unitary
    (Chains.evMate (shR).S.X.chiL) (Chains.evMate_chi_unitary (shR).S.X (hsdR) (shR).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (shR).S.M_supp
    (Chains.unitRight_Md (hsdR) (shR).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inr l₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inr l₀)) e)
    (shR).S.A.unit (shR).S.A.ev (shR).S.hs yA hyA

include h_vv in
/-- **(Section 15) on the square of the probe of the mirror shore at the slot `l₀` from the frame of the cell**
(Lemma 15.16 at the conjugate total-zero pair, (c)): the mirror of `famCellSquareL`. -/
theorem famCellSquareR (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) A) (yA : 𝟙_ _ ⟶ A) (hyA : yA ≠ 0)
    (tr₁ : c₁.Transparent yA) (tr₂ : c₂.Transparent yA)
    (hc₁ : RangeActual (actc) (rangeTensor _ ((rlc) (.P true)) rT) (rangeTensor _ rT ((rlc) (.P true))) c₁.map.hom)
    (hc₂ : RangeActual (actc) (rangeTensor _ ((rlc) (.P true)) rT) (rangeTensor _ rT ((rlc) (.P true))) c₂.map.hom)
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
  have ur₁ : c₁.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c₁.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c₁.map.hom ≫ c₁.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom c₁.unitary_left, congrArg InducedCategory.Hom.hom c₁.unitary_right⟩
  have ur₂ : c₂.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c₂.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c₂.map.hom ≫ c₂.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom c₂.unitary_left, congrArg InducedCategory.Hom.hom c₂.unitary_right⟩
  refine (fam_cell_isometry_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv rT).elim fun K hK => hK.elim fun ιE hιE => ?_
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
    _ (restrictFrame_isometry (rangeTensor _ (rangeTensor _ ((rlc) (.M true)) rT) ((rlc) (.Md true))) hιE.2) _ _
    (fam_cell_reduce_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ rT
      c₁ hc₁ ur₁ hιE.1 hιE.2)
    (fam_cell_reduce_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ rT
      c₂ hc₂ ur₂ hιE.1 hιE.2)
    (fun _ hyZ hp₁ hp₂ => cellCarrierPassR_pairAgreeConj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT _ hc₁ ur₁ hιE.1 hιE.2 lxfer d _ hc₂ ur₂
      (fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map hmul₁)
      (fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map
        hunit₁)
      (fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map hmul₂)
      (fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map
        hunit₂) hyZ hp₁ hp₂)

set_option maxHeartbeats 1250000 in
include h_vv in
/-- **(Section 15) on the powers for the probe of the mirror shore at the slot `l₀`** (Lemma 15.16 at the conjugate
total-zero pair, (c) at the frame of the cell): the mirror of `famCellCompareL`. -/
theorem famCellCompareR (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    (rT : ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) y).range))
    (hc₁ : RangeActual (actc) (rangeTensor _ ((rPR) k hk) rT) (rangeTensor _ rT ((rPR) k hk))
      (Detectors.Alpha.probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) k y).hom)
    (hc₂ : RangeActual (actc) (rangeTensor _ ((rPR) k hk) rT) (rangeTensor _ rT ((rPR) k hk))
      (Detectors.Passage.inverse (((Fam) law).letters y (.inr (.inl k)))).map.hom) :
    (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) k ((Lift) k).n y ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) =
      (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerInverse (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
          law y k ((Lift) k).n ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) := by
  subst hk
  by_cases h0 : Detectors.Alpha.lstate (Lifts) (.inr (.inr y)) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := Ext) (S := Sides) (side := ofLex) (Ru) (Lifts) (URet) (Fix) y h0)
  have rule := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inr l₀) ((Sides) (.inr l₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inr l₀))
    ((Cut) (.inr l₀)) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (hsdR)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y)))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr y)))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inr l₀) y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) y h0)
  exact (congrArg (fun t => (((Lift) (.inr l₀)).incl ▷ ((Lifts) y).range) ≫ t ≫
      (((Lifts) y).range ◁ (EDag).adjoint ((Lift) (.inr l₀)).incl))
    (Detectors.Alpha.powerCross_eq (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr l₀) _ y rule)).trans
    (famCellSquareR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer rT (Detectors.Alpha.probeCrossPassage (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr l₀) y
        rule)
      (Detectors.Passage.inverse (((Fam) law).letters y (.inr (.inl (.inr l₀)))))
      (Detectors.Alpha.lstate (Lifts) (.inr (.inr y))) h0
      (Detectors.Alpha.probeCrossPassage_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix)
        (Hut) (.inr l₀) y rule)
      (Detectors.Alpha.inverse_letters_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts)
        (URet) (Fix) (Hut) law y (.inr (.inl (.inr l₀))))
      hc₁ hc₂
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inr l₀) y rule))
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inr l₀) y rule))
      (Detectors.Alpha.inverse_rel_mul (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
        law y (.inr l₀))
      (Detectors.Alpha.inverse_rel_unit (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
        law y (.inr l₀)))

end SymPlGH.Evaluation.Odd.Record
