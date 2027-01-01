module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarrier
public import SymPlGH.Evaluation.Odd.Record.PaddedExtCompare
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress
public import SymPlGH.Evaluation.Odd.Structure.ShoreCutUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The symmetry of the crossings of the vacuum lifts at the cell of the last pair of slots (Section 15)

Section 15 (the passage of the full P through Y exists, and that of Y through P exists
and is natural for the structure of P by Lemma 15.16; at the p cut both give, the second inverted, actual
ordinary passages `D ⊗ pY → pY ⊗ D`, which agree on every total-zero word on D, so `c_(Y,X) c_(X,Y) = 1`),
at the two vacuum lifts of the cell whose shores are kept last (Lemma 15.16).

For the vacuum lift `x` and the lift `y`, the two passages of the probe `P` of `x` through the range `Y` of `y` are the
passage of the full probe through the realized `y` (unitary by Lemma 15.16 at the range of the realization,
`Shores.isoRule`) and the inverse of the passage of `y` through the realized probe (natural for the product and the unit
of `P` by Lemma 15.16). Both are actual, both pass the state of `y` literally, and their restricted full-frame padded
passages `c^A` are scaled members of the fine palette at one chart with checkerboard blocks, so they agree on the
vacuum range (`cellCarrierPass_vacuumAgree`, Section 15); read back through the padding of the probe, their
compressions to the letter of `x` agree (`Shores.extPadding_compare`). These compressions are the crossing of `x`
through `y` and the inverse of the crossing of `y` through `x` (`LiftVacuum.liftCross_eq`,
`LiftVacuum.liftCross_adjoint`). When the state of `y` vanishes, the unit of the category has vanishing identity and
every two maps agree.

* `cell_ext_probe`: the probe of each side of the chains of the cell is the descended probe of its shore;
* `cellRuleL`, `cellRuleR`: Lemma 15.16 at the range of the realization of a lift of any family at the cell, for the
  word passages of the two probes;
* `cellLiftCompareL`, `cellLiftCompareR`: the comparison at the vacuum of the left and of the mirror probe;
* `cellLastLiftSymm`: **(Section 15) for the vacuum lifts at the cell** (`liftSymm_of_vacua`).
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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)

open scoped Notation.Shc Notation.rlc Notation.actc RNatCell.Notation.Pc RNatCell.Notation.passc RNatCell.Notation.Bc_2
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hac RNatCell.Notation.hunitc RNatCell.Notation.hkc
  Notation.ExtC Notation.EDagC Notation.EActC_2 Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Real_cellJ Notation.Retr Notation.URet
  Notation.Fix_cellJ Notation.Hut_cellJ Notation.Vac RNatCell.Notation.Alph Notation.Law Notation.Fam Notation.RT
  RNatCell.Notation.hostR RNatCell.Notation.hsdR RNatCell.Notation.hacR RNatCell.Notation.hunitR RNatCell.Notation.hkR
  Notation.LinclC Notation.LwordC Notation.LstC

/-- The probe of each side of the chains of the cell with the projection letters is the descended probe of its shore
read with the projection letters. -/
theorem cell_ext_probe (b : Bool) :
    ((ExtC).side b).probe = ReadWords.frobeniusInl (B' := ReadWords.projRead (act₀ := actc))
      (((Shc).liftProbe b).toFrobeniusP' ((Shc).liftEA_evNorm b)) := by
  cases b <;> rfl

section Rule

variable {Ξ : Type} {σ : Ξ → Bool} (X : ∀ x, Detectors.TotalZeroLift ((ExtC).side (σ x)))
  (fix : ∀ x, ((ExtC).side (σ x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (σ x)).unitPow (X x).n)

set_option hygiene false in
local notation "LinclX " y:max => Detectors.Alpha.lincl (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X
  (.inr (.inr y))
set_option hygiene false in
local notation "LwordX " y:max => Detectors.Alpha.lword (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X
  (.inr (.inr y))
open scoped Notation.LstX

include fix in
/-- **(Lemma 15.16) at the realization of a lift** (`Shores.isoRule` at the left shore): for a
family of lifts at the cell
and a lift `y` of it with a nonzero state, the range projection of the realization of `y` passes the word passage of
the left probe through the realization word. -/
theorem cellRuleL (y : Ξ) (h0 : (LstX y) ≠ 0) :
    (((ExtC).side false).probe.obj ◁ ((EDagC).adjoint (LinclX y) ≫ (LinclX y))) ≫
        ((ExtC).probeWordPassage ((ExtC).side false) (LwordX y)).map =
      ((ExtC).probeWordPassage ((ExtC).side false) (LwordX y)).map ≫
        (((EDagC).adjoint (LinclX y) ≫ (LinclX y)) ▷ ((ExtC).side false).probe.obj) :=
  (Shc).isoRule O.res hV hp (actc) (ExtC) false ((ExtC).side false)
    (cell_ext_probe M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (ChainData.FamilyLaws.laws (D := ExtC) (S := (ExtC).side) false)
    (ChainData.FamilyLaws.mul_actual (D := ExtC) (S := (ExtC).side) false)
    (ChainData.FamilyLaws.unit_actual (D := ExtC) (S := (ExtC).side) false)
    (Fine.wordCar (Pc) (rlc (.D false)).base) ((passc) (rlc (.D false)).base) (hostc).k (hostc).kiso (hostc).krange
    (hostc).hpA (hsdc)
    ⟨_, M.leftSide.ones_passesLiterally O hV hp pDL, M.leftSide.onesCol_S_ne_zero,
      M.leftSide.cut_unit_seed O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true r₀)⟩
    ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.leftSide.cut_cup_reads O hV hp _ pDL pAR pL1 pLv (M.outerFamily.sort_slotAt true r₀) Z hZ⟩
    (LinclX y)
    ((Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X y) (LstX y)
    (Detectors.Alpha.lstate_lincl_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix (Hut)
      false y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix y h0)

include fix in
/-- **(Lemma 15.16) at the realization of a lift** at the mirror shore: for a family of lifts at the
cell and a lift `y` of
it with a nonzero state, the range projection of the realization of `y` passes the word passage of the mirror probe
through the realization word. -/
theorem cellRuleR (y : Ξ) (h0 : (LstX y) ≠ 0) :
    (((ExtC).side true).probe.obj ◁ ((EDagC).adjoint (LinclX y) ≫ (LinclX y))) ≫
        ((ExtC).probeWordPassage ((ExtC).side true) (LwordX y)).map =
      ((ExtC).probeWordPassage ((ExtC).side true) (LwordX y)).map ≫
        (((EDagC).adjoint (LinclX y) ≫ (LinclX y)) ▷ ((ExtC).side true).probe.obj) :=
  (Shc).isoRule O.res hV hp (actc) (ExtC) true ((ExtC).side true)
    (cell_ext_probe M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (ChainData.FamilyLaws.laws (D := ExtC) (S := (ExtC).side) true)
    (ChainData.FamilyLaws.mul_actual (D := ExtC) (S := (ExtC).side) true)
    (ChainData.FamilyLaws.unit_actual (D := ExtC) (S := (ExtC).side) true)
    (Fine.wordCar (Pc) (rlc (.D true)).base) ((passc) (rlc (.D true)).base) (hostR).k (hostR).kiso (hostR).krange
    (hostR).hpA (hsdR)
    ⟨_, M.rightSide.ones_passesLiterally O hV hp pDR, M.rightSide.onesCol_S_ne_zero,
      M.rightSide.cut_unit_seed O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l₀)⟩
    ⟨1, 1, by rw [Matrix.conjTranspose_one, Matrix.mul_one, one_smul], one_ne_zero,
      fun Z hZ => M.rightSide.cut_cup_reads O hV hp _ pDR pAL pR1 pRv (M.outerFamily.sort_slotAt false l₀) Z hZ⟩
    (LinclX y)
    ((Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := σ) (Real) (Retr) X (URet) fix).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X y) (LstX y)
    (Detectors.Alpha.lstate_lincl_transparent (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix (Hut)
      true y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := ExtC) (S := (ExtC).side) (side := σ) (Real) X fix y h0)

end Rule

set_option hygiene false in
local notation "CPL" => Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts)
  false y rule
set_option hygiene false in
local notation "CQL" => Detectors.Passage.inverse ((Fam).letters y (.inr (.inl false)))
set_option hygiene false in
local notation "CPR" => Detectors.Alpha.probeCrossPassage (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts)
  true y rule
set_option hygiene false in
local notation "CQR" => Detectors.Passage.inverse ((Fam).letters y (.inr (.inl true)))

/-- **The comparison at the vacuum of the left probe** (Section 15, with the comparison of two passages at the frame):
the passage of the left probe through the realized lift `y` and the inverse of the passage of `y` through the realized
left probe have equal compressions to the letter of the vacuum lift of the left probe (`Shores.extPadding_compare` with
the comparison `cellCarrierPass_vacuumAgree` at the frame). -/
theorem cellLiftCompareL (y : Bool) :
    (((Vac) false).ι ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.probeCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false y ≫
        (((Lifts) y).range ◁ (EDagC).adjoint ((Vac) false).ι) =
      (((Vac) false).ι ▷ ((Lifts) y).range) ≫ (EDagC).adjoint (((Fam).letters y (.inr (.inl false))).map) ≫
        (((Lifts) y).range ◁ (EDagC).adjoint ((Vac) false).ι) := by
  by_cases h0 : (LstC y) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := ExtC) (S := (ExtC).side) (side := id) (Retr) (Lifts) (URet) (Fix)
        y h0)
  have rule := cellRuleL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (Lifts) (Fix) y h0
  have hι : (rlc (.D false)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) (rlc (.D false)).base).hom = (hostc).k := by
    change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact (Shc).extPadding_compare (rlc) false (hac) (hunitc) (hsdc) hι (hostc).kiso (hostc).krange (hostc).hpA (hkc)
    (hostc).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (CPL) (CQL)
    (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) false y)
    ((EActC).adjoint_mem (Detectors.Alpha.DetectorFamily.letters_actual (Fam) y (.inr (.inl false))))
    ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) false y rule))
    ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) false y rule))
    (Detectors.Alpha.inverse_rel_mul (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (Lifts) (URet) (Fix)
      (Hut) (Law) y false)
    (Detectors.Alpha.inverse_rel_unit (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (Lifts) (URet) (Fix)
      (Hut) (Law) y false)
    (LstC y) h0
    (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) (Fix)
      (Hut) false y rule)
    (((Vac) y).inverse_transparent (Real) (Retr) (URet) (Fix) (Hut) (Law) false)
    ((Vac) false).ι (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw false) (M.leftVacuum d).hom (d.vacuumProj_hermitian false).eq (d.vacuumProj_idem false).eq
    (M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀))
    ((cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      false).trans (cellVacE_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw))
    (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
      cellCarrierPass_vacuumAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv (RT y) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂)

/-- **The comparison at the vacuum of the mirror probe** (Section 15, with the comparison of two passages at the
frame). -/
theorem cellLiftCompareR (y : Bool) :
    (((Vac) true).ι ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.probeCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) true y ≫
        (((Lifts) y).range ◁ (EDagC).adjoint ((Vac) true).ι) =
      (((Vac) true).ι ▷ ((Lifts) y).range) ≫ (EDagC).adjoint (((Fam).letters y (.inr (.inl true))).map) ≫
        (((Lifts) y).range ◁ (EDagC).adjoint ((Vac) true).ι) := by
  by_cases h0 : (LstC y) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := ExtC) (S := (ExtC).side) (side := id) (Retr) (Lifts) (URet) (Fix)
        y h0)
  have rule := cellRuleR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (Lifts) (Fix) y h0
  have hι : (rlc (.D true)).j ≫ (Fine.wordIso O.res hV hp (Pc) (passc) (rlc (.D true)).base).hom = (hostR).k := by
    change (((hostR).k ≫ 𝟙 _) ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.comp_id]
  exact (Shc).extPadding_compare (rlc) true (hacR) (hunitR) (hsdR) hι (hostR).kiso (hostR).krange (hostR).hpA (hkR)
    (hostR).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (CPR) (CQR)
    (Detectors.Alpha.probeCross_actual (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) true y)
    ((EActC).adjoint_mem (Detectors.Alpha.DetectorFamily.letters_actual (Fam) y (.inr (.inl true))))
    ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) true y rule))
    ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := ExtC) (S := (ExtC).side)
      (side := id) (Real) (Lifts) true y rule))
    (Detectors.Alpha.inverse_rel_mul (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (Lifts) (URet) (Fix)
      (Hut) (Law) y true)
    (Detectors.Alpha.inverse_rel_unit (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (Lifts) (URet) (Fix)
      (Hut) (Law) y true)
    (LstC y) h0
    (Detectors.Alpha.probeCrossPassage_transparent (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) (Fix)
      (Hut) true y rule)
    (((Vac) y).inverse_transparent (Real) (Retr) (URet) (Fix) (Hut) (Law) true)
    ((Vac) true).ι (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw true) (M.rightVacuum d).hom (d.vacuumProj_hermitian true).eq (d.vacuumProj_idem true).eq
    (M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l₀))
    ((cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      true).trans (cellVacE_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw))
    (fun isoE rangeE F₁ F₂ hF₁ hF₂ ur₁ ur₂ hm₁ hu₁ hm₂ hu₂ _ hyK h₁ h₂ =>
      cellCarrierPassR_vacuumAgree M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw h_vv (RT y) F₁ hF₁ ur₁ isoE rangeE lxfer d F₂ hF₂ ur₂ hm₁ hu₁ hm₂ hu₂ hyK h₁ h₂)

include h_vv lxfer in
/-- **(for Lemma 15.17) for the vacuum lifts at the cell of the last pair of slots**: the crossings
of the two vacuum lifts
are symmetric, `c_(Y,X) c_(X,Y) = 1` (`Detectors.Alpha.liftSymm_of_vacua` with the comparisons at the vacua of the two
probes). -/
theorem cellLastLiftSymm :
    Detectors.Alpha.LiftSymm (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Lifts) :=
  Detectors.Alpha.liftSymm_of_vacua (D := ExtC) (S := (ExtC).side) (side := id) (Real) (Retr) (Lifts) (URet) (Fix)
    (Hut) (Law) (Vac) fun x y => by
      cases x
      · exact cellLiftCompareL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
          hw h_vv lxfer y
      · exact cellLiftCompareR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
          hw h_vv lxfer y

end SymPlGH.Evaluation.Odd.Record
