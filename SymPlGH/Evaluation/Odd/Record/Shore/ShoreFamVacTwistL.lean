module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The slot action at the vacuum lifts of the left shores of the family (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16 (the vacuum lift `P_B B`, `P_B` the descent of the cut opened
vacuum `F(P₀)`), Lemma 15.16.

A slot permutation `g` carrying the slot of the left shore at `j` to that at `j'` carries the vacuum of the probe of
the shore to that at `j'`: both are descents of the cut of the opened vacuum, and the opened vacuum is a natural map of
the carrier, so its opening is a map of twisted correspondences (`twistCarrierHom`), and so is its cut
(`twistCutDι`) and the descent (`famVacTwistL`). With the probe, its chains and its realized unit
(`famProbeTwistL`, `famLettersTwistL`, `famRealTwistL`) this is **the slot action at the vacuum lifts of the left
shores** (`famVacLiftTwistL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (g : SlotPerm (S.outer.slotCount O.sort))
  (j j' : Fin (M.outerFamily.slotCount O.sort true))
  (hgj : slotPerm O.sort g (M.outerFamily.slotAt O.sort true j) = M.outerFamily.slotAt O.sort true j')

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

open scoped Notation.Ext Notation.Sides

set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

open scoped Notation.FReal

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

set_option hygiene false in
local notation "MapL" => Detectors.famCoordinates_map_inl (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

open scoped Notation.uL Notation.sj Notation.sj' Notation.TwL_3 Notation.TwCutι_2 Notation.PTL Notation.VacE
  Notation.VacLift Notation.TwVac_2

/-- **The vacua of the probes of the left shores at `j` and `j'` are intertwined** (Lemmas 15.16 and 13.27):
the descents of the cuts of the opened vacuum. -/
theorem famVacTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.TwistIso.Intertwines ((PTL) k k' hk hk') ((PTL) k k' hk hk') ((VacE) k).hom ((VacE) k').hom := by
  subst hk hk'
  exact BimCat.mat_comm_of_eq ((Category.id_comp _).trans (Category.comp_id _))
    ((Category.id_comp _).trans (Category.comp_id _)) ((TwL).descend (TwVac)).comm

/-- **The projections of the vacuum lifts of the left shores at `j` and `j'` are intertwined**, on the first powers
of the probes. -/
theorem fam_vac_proj_twist_l (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.TwistIso.Intertwines (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTL) k k' hk hk') 1)
      (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTL) k k' hk hk') 1)
      (BimCat.adj ((VacLift) k).incl.hom ≫ ((VacLift) k).incl.hom)
      (BimCat.adj ((VacLift) k').incl.hom ≫ ((VacLift) k').incl.hom) :=
  BimCat.mat_comm_of_eq
    ((congrArg InducedCategory.Hom.hom ((famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots hw d c₀ k).incl_proj)).trans (MonoidalCategory.tensorHom_id _ _).symm)
    ((congrArg InducedCategory.Hom.hom ((famVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots hw d c₀ k').incl_proj)).trans (MonoidalCategory.tensorHom_id _ _).symm)
    (BimCat.TwistIso.tensorHom_comm _ _ _ _
      (famVacTwistL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j' hgj k
        k' hk hk')
      ((Matrix.mul_one _).trans (Matrix.one_mul _).symm))

/-- **The slot action at the vacuum lifts of the left shores at `j` and `j'`** (Lemmas 13.27 and 15.16). -/
def famVacLiftTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.LiftTwist (Ext) (uL) (FReal) 1 k k' ((VacLift) k).incl ((VacLift) k').incl where
  uP := (PTL) k k' hk hk'
  letters := famLettersTwistL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j'
    hgj k k' hk hk'
  real := famRealTwistL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j' hgj
    k k' hk hk'
  proj := fam_vac_proj_twist_l M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j'
    hgj k k' hk hk'

end SymPlGH.Evaluation.Odd.Record
