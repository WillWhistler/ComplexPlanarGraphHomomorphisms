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
# Lemma 15.16 for the total-zero lifts at the slots of the cell, through the frame of the cell

Section 15 (the passage of the full P through Y exists, and that of Y through P exists
and is natural for the structure of P by Lemma 15.16; at the p cut both give, the second inverted, actual
ordinary passages `D ⊗ pY → pY ⊗ D`, which agree on every total-zero word on D, so `c_(Y,X) c_(X,Y) = 1`),
on the square `P ⊗ (P ⊗ 𝟙)` of the probe of the lift `x`, for the lifts of the family at the slots of the
cell (the left shore `inl r₀`, the mirror shore `inr l₀`; by Section 15 the argument also works for one
slot of each sort kept last together).

For the probe of the lift `x` at the slot `r₀` and a lift `y` at a slot of the cell, the two passages of the probe
through the range of `y` are the passage through the realized `y` (with the projection rule Lemma 15.16 at its range,
`Shores.isoRule`) and the inverse of the passage of `y` through the realized probe. Their ordinary passages at the
padding of `x` reduce to the restricted full-frame padded passages `c^A` of the frame of the cell
(`Shores.frame_reduces`, the family and the cell having the same shores at the slots of the cell), and these agree on
the total-zero pair
(`cellCarrierPass_pairAgree`, Lemma 15.16) as soon as they pass a common nonzero vector literally; so the compressions
of the passages of `P ⊗ (P ⊗ 𝟙)` to the lift `x` agree (`PaddingPresentations.compare_square_of_frame`).

* `fam_cell_pad_read_l`, `fam_cell_reduce_l`: the ordinary passages of the padding of the left shore at `r₀` read the
  padded square, and reduce to the restricted full-frame padded passages of the cell;
* `fam_cell_mul_rel_l`, `fam_cell_unit_rel_l`: the product and unit relations of a passage of the probe, read at the probe of
  the cell;
* `fam_cell_flip_l`, `fam_cell_pad_ne_l`: the padded unit state is passed literally through the unit, and the padding of a
  nonzero state is nonzero at it;
* `fam_cell_isometry_l`, `famCellSquareL`: an isometry onto the range of the padded carrier, and the equality of the
  compressions of the squares of two passages of the probe from their agreement at the frame of the cell;
* `famCellCompareL`: **(Section 44) on the powers for the probe of the left shore at `r₀`**, for
  every lift `y` whose range
  carries a range letter at the cell for which both passages are range-actual. It is indexed by a shore `k` equal to
  the slot `r₀`, as in `famCellLiftDataL`.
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
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hsdc

without_info_trees
open scoped RNatCell.Notation.hac

without_info_trees
open scoped RNatCell.Notation.hunitc

without_info_trees
open scoped RNatCell.Notation.hkc

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
set_option hygiene false in
local notation "shL" => (Fm).toShores.sh (.inl r₀)

without_info_trees
open scoped Notation.hsdL

without_info_trees
set_option hygiene false in
local notation "Fam" => Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
  (Fix) (Hut)

without_info_trees
open scoped Notation.PL

without_info_trees
set_option hygiene false in
local notation "RdL" => fun (A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)) =>
  ((Fm).toShores.read (.M (.inl r₀)) ⊗ (EReal) A) ⊗ (Fm).toShores.read (.Md (.inl r₀))

/-- **The ordinary passages of the padding of the left shore at `r₀` read the padded square** of every passage of
the probe (`wordPadding_readSq` at the padding of the family). -/
theorem fam_cell_pad_read_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A) :
    Coord.mat (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage c).map =
      Fine.presentCutRight O.res hV hp ((Cut) (.inl r₀)) ((RdL) A) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀)) *
        Fine.balMat (show (shL).S.X.DF.obj ⊗ (RdL) A ⟶ (RdL) A ⊗ (shL).S.X.DF.obj from
          Chains.padPass BimCat.bimMonoidalDagger (shL).S.X.chiL
            (Chains.evMate (A := (shL).S.A) (shL).S.X.chiL) c.map.hom) *
        (Fine.presentCut O.res hV hp ((Cut) (.inl r₀)) ((RdL) A) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀)))ᴴ :=
  wordPadding_readSq O.res hV hp ((Cut) (.inl r₀)) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀))
    (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inl r₀)))
    (h := Sum.inl (.Md (.inl r₀))) (x := Sum.inl (.P (.inl r₀))) (shL).S.X.chiL (shL).S.X.chiL_unitary
    (Chains.evMate (shL).S.X.chiL) (Chains.evMate_chi_unitary (shL).S.X (hsdL) (shL).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (shL).S.M_supp
    (Chains.unitRight_Md (hsdL) (shL).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e) c.map

set_option maxHeartbeats 250000 in
/-- **The ordinary passages of the padding of the left shore at `r₀` reduce to the restricted full-frame padded
passages `c^A` of the frame of the cell** (`Shores.frame_reduces`), for every unitary range-actual passage of the probe
through a carrier read as a range at the cell. -/
theorem fam_cell_reduce_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A)) (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A)
    (hc : RangeActual (actc) (rangeTensor _ ((rlc) (.P false)) rT) (rangeTensor _ rT ((rlc) (.P false))) c.map.hom)
    (ur : c.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c.map.hom ≫ c.map.hom = 𝟙 _)
    {K : Type} [Fintype K] [DecidableEq K]
    {ιE : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT)
      ((rlc) (.Md false))).base) K ℂ}
    (isoE : ιEᴴ * ιE = 1)
    (rangeE : ιE * ιEᴴ =
      padRangeMember (Bc) (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT) ((rlc) (.Md false)))) :
    Detectors.CarrierReduces (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage c).map
      (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT
        _ hc ur isoE rangeE).map
      (Coord.dagger.adjoint (Coord.ofMat (X := ((Pad) (.inl r₀)).toPaddingData.padObj A) (Y := ⟨K⟩)
        (ιEᴴ * rangeFrame (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT) ((rlc) (.Md false)))))) := by
  have hι : ((rlc) (.D false)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) ((rlc) (.D false)).base).hom =
      (hostc).k := by
    change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact (Shc).frame_reduces (rlc) false (hac) (hunitc) (hsdc) rT _ hc (hostc).k hι (hostc).kiso
    (hostc).krange (hostc).hpA (hkc) (hostc).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ur isoE
    rangeE (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage c)
    (fam_cell_pad_read_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hw c₀ c)

/-- The product relation of a passage of the probe of the left shore at `r₀`, read at the probe of the cell. -/
theorem fam_cell_mul_rel_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (F : (PL) ⊗ A ⟶ A ⊗ (PL))
    (h : MoritaDict.Rel (MoritaDict.tens F F) F ((Sides) (.inl r₀)).probe.mul ((Sides) (.inl r₀)).probe.mul) :
    MoritaDict.Rel (MoritaDict.tens F.hom F.hom) F.hom ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP := by
  change MoritaDict.Rel _ _ (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inl r₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inl r₀)))).mul
    (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inl r₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inl r₀)))).mul at h
  simp only [(Fm).toShores.frobeniusInl_mul (Act) (.inl r₀)] at h
  exact congrArg InducedCategory.Hom.hom h

/-- The unit relation of a passage of the probe of the left shore at `r₀`, read at the probe of the cell. -/
theorem fam_cell_unit_rel_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (F : (PL) ⊗ A ⟶ A ⊗ (PL))
    (h : MoritaDict.Rel (MoritaDict.unitDict A) F ((Sides) (.inl r₀)).probe.unit ((Sides) (.inl r₀)).probe.unit) :
    MoritaDict.Rel (MoritaDict.unitDict ((EReal) A)) F.hom ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP := by
  change MoritaDict.Rel _ _ (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inl r₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inl r₀)))).unit
    (ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := Act))
      (((Fm).toShores.liftProbe (.inl r₀)).toFrobeniusP' ((Fm).toShores.liftEA_evNorm (.inl r₀)))).unit at h
  simp only [(Fm).toShores.frobeniusInl_unit (Act) (.inl r₀)] at h
  exact congrArg InducedCategory.Hom.hom h

include h_vv in
/-- **An isometry onto the range of the member `E_T`** of the padded carrier `M T Mᵛ` at the left shore of the cell. -/
theorem fam_cell_isometry_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A)) :
    ∃ (k : ℕ) (ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT)
      ((rlc) (.Md false))).base) (Fin k) ℂ),
      ιᴴ * ι = 1 ∧
        ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT) ((rlc) (.Md false))) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (padRangeMember_conjTranspose (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)
    (padRangeMember_mul_self (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv)

without_info_trees
set_option hygiene false in
local notation "U0L" => BimCat.mat ((shL).S.A.unit ≫
    ((ρ_ (ReadWords.extRead (Act) (Fm).toShores.read (Sum.inl (.M (.inl r₀))))).inv ▷
      ReadWords.extRead (Act) (Fm).toShores.read (Sum.inl (.Md (.inl r₀))))) *ᵥ
  (BimCat.mat (shL).S.G.p *ᵥ (cornerRefFrobenius hV).coordV 1)

/-- **The ordinary passage of the padding of the left shore at `r₀` through the unit passes the padded unit state
literally** (`wordPadding_flipUnit_of_pass`). -/
theorem fam_cell_flip_l (xv : ((Pad) (.inl r₀)).toPaddingData.Xo.ι → ℂ) :
    Coord.mat (((Pad) (.inl r₀)).toPaddingData.ordinaryPassage (Passage.throughUnit _)).map *ᵥ
        (fun p => xv p.1 * (U0L) p.2) = fun p => (U0L) p.1 * xv p.2 :=
  Fine.wordPadding_flipUnit_of_pass O.res hV hp ((Cut) (.inl r₀)) ((CutPass) (.inl r₀))
    ((Cutι) (.inl r₀)) (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inl r₀)))
    (h := Sum.inl (.Md (.inl r₀))) (x := Sum.inl (.P (.inl r₀))) (shL).S.X.chiL (shL).S.X.chiL_unitary
    (Chains.evMate (shL).S.X.chiL) (Chains.evMate_chi_unitary (shL).S.X (hsdL) (shL).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (shL).S.M_supp
    (Chains.unitRight_Md (hsdL) (shL).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e)
    (shL).S.A.unit (Chains.unit_pass_chiL (shL).S.X (hsdL) (shL).S.he) (shL).S.G.p_idem xv

/-- **The padding of the left shore at `r₀` of a nonzero state is nonzero at the padded unit state**
(`wordPadding_padMap_ne_zero`). -/
theorem fam_cell_pad_ne_l {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)} (yA : 𝟙_ _ ⟶ A)
    (hyA : yA ≠ 0) : Coord.mat (((Pad) (.inl r₀)).toPaddingData.padMap yA) *ᵥ (U0L) ≠ 0 :=
  Fine.wordPadding_padMap_ne_zero O.res hV hp ((Cut) (.inl r₀)) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀))
    (read := ReadWords.extRead (Act) (Fm).toShores.read) (m := Sum.inl (.M (.inl r₀)))
    (h := Sum.inl (.Md (.inl r₀))) (x := Sum.inl (.P (.inl r₀))) (shL).S.X.chiL (shL).S.X.chiL_unitary
    (Chains.evMate (shL).S.X.chiL) (Chains.evMate_chi_unitary (shL).S.X (hsdL) (shL).S.he)
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (shL).S.M_supp
    (Chains.unitRight_Md (hsdL) (shL).S.M_supp)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerLeft_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e)
    (fun e => ((Fm).toShores.extEA (Act) (.inl r₀)).whiskerRight_md_injective
      ((Fm).toShores.extEA_evNorm (Act) (.inl r₀)) e)
    (shL).S.A.unit (shL).S.A.ev (shL).S.hs yA hyA

include h_vv in
/-- **(Section 15) on the square of the probe of the left shore at the slot `r₀` from the frame of
the cell** (Section 15): two passages of the probe through a carrier read as a range at the cell,
range-actual and unitary, natural for
the product and the unit of the probe and passing a nonzero state literally, have equal compressions of their passages
of `P ⊗ (P ⊗ 𝟙)` to the total-zero lift at `r₀`. -/
theorem famCellSquareL (lxfer : LocalToFine D period M.X hl hr)
    {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rT : ReadWords.RangeLetterData (actc) ((EReal) A))
    (c₁ c₂ : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PL) A) (yA : 𝟙_ _ ⟶ A) (hyA : yA ≠ 0)
    (tr₁ : c₁.Transparent yA) (tr₂ : c₂.Transparent yA)
    (hc₁ : RangeActual (actc) (rangeTensor _ ((rlc) (.P false)) rT) (rangeTensor _ rT ((rlc) (.P false))) c₁.map.hom)
    (hc₂ : RangeActual (actc) (rangeTensor _ ((rlc) (.P false)) rT) (rangeTensor _ rT ((rlc) (.P false))) c₂.map.hom)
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
  have ur₁ : c₁.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c₁.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c₁.map.hom ≫ c₁.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom c₁.unitary_left, congrArg InducedCategory.Hom.hom c₁.unitary_right⟩
  have ur₂ : c₂.map.hom ≫ BimCat.bimMonoidalDagger.adjoint c₂.map.hom = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint c₂.map.hom ≫ c₂.map.hom = 𝟙 _ :=
    ⟨congrArg InducedCategory.Hom.hom c₂.unitary_left, congrArg InducedCategory.Hom.hom c₂.unitary_right⟩
  refine (fam_cell_isometry_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv rT).elim fun K hK => hK.elim fun ιE hιE => ?_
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
    _ (restrictFrame_isometry (rangeTensor _ (rangeTensor _ ((rlc) (.M false)) rT) ((rlc) (.Md false))) hιE.2) _ _
    (fam_cell_reduce_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ rT
      c₁ hc₁ ur₁ hιE.1 hιE.2)
    (fam_cell_reduce_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ rT
      c₂ hc₂ ur₂ hιE.1 hιE.2)
    (fun _ hyZ hp₁ hp₂ => cellCarrierPass_pairAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw h_vv rT _ hc₁ ur₁ hιE.1 hιE.2 lxfer d _ hc₂ ur₂
      (fam_cell_mul_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map hmul₁)
      (fam_cell_unit_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₁.map
        hunit₁)
      (fam_cell_mul_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map hmul₂)
      (fam_cell_unit_rel_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ c₂.map
        hunit₂) hyZ hp₁ hp₂)

set_option maxHeartbeats 1250000 in
include h_vv in
/-- **(Section 15) on the powers for the probe of the left shore at the slot `r₀`** (Lemma 15.16 at the frame of the
cell): for a lift `y` whose range carries a range letter at the cell for which the passage of the probe through the
realized `y` and the inverse of the passage of `y` through the realized probe are range-actual, the two compressions
of `liftSymm_of_powers` agree. -/
theorem famCellCompareL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    (rT : ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) y).range))
    (hc₁ : RangeActual (actc) (rangeTensor _ ((rPL) k hk) rT) (rangeTensor _ rT ((rPL) k hk))
      (Detectors.Alpha.probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) k y).hom)
    (hc₂ : RangeActual (actc) (rangeTensor _ ((rPL) k hk) rT) (rangeTensor _ rT ((rPL) k hk))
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
  have rule := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inl r₀) ((Sides) (.inl r₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inl r₀))
    ((Cut) (.inl r₀)) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (hsdL)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y)))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr y)))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inl r₀) y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) y h0)
  exact (congrArg (fun t => (((Lift) (.inl r₀)).incl ▷ ((Lifts) y).range) ≫ t ≫
      (((Lifts) y).range ◁ (EDag).adjoint ((Lift) (.inl r₀)).incl))
    (Detectors.Alpha.powerCross_eq (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inl r₀) _ y rule)).trans
    (famCellSquareL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer rT (Detectors.Alpha.probeCrossPassage (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inl r₀) y
        rule)
      (Detectors.Passage.inverse (((Fam) law).letters y (.inr (.inl (.inl r₀)))))
      (Detectors.Alpha.lstate (Lifts) (.inr (.inr y))) h0
      (Detectors.Alpha.probeCrossPassage_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix)
        (Hut) (.inl r₀) y rule)
      (Detectors.Alpha.inverse_letters_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts)
        (URet) (Fix) (Hut) law y (.inr (.inl (.inl r₀))))
      hc₁ hc₂
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inl r₀) y rule))
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inl r₀) y rule))
      (Detectors.Alpha.inverse_rel_mul (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
        law y (.inl r₀))
      (Detectors.Alpha.inverse_rel_unit (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
        law y (.inl r₀)))

end SymPlGH.Evaluation.Odd.Record
