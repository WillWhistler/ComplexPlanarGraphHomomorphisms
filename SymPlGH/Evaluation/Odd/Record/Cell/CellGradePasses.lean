module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeWord
public import SymPlGH.Evaluation.Odd.Fine.RangeTwistPass
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftProductPassages
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the word of the grade code through the letters (Section 15)

Lemma 15.17 (the passages of the opened word of a code through `W` and `Wᵛ`: unitary, actual,
keeping the projection, passing the product and flipping the unit, the passage through `Wᵛ` the genuine mate of the
passage through `W`), Lemma 15.17 (the grade code `G = G_R × G_L`, the twisted product of the codes of the two
probes), Lemma 15.16 (the joint crossing is the identity through `W` and `Wᵛ`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the words with the projection letters:

* `cellGradePass`: **the passage of the squares of the two probes through a letter**, `(P_R P_R)(P_L P_L)`, factor
  after factor, from the chains of the two probes; actual (`cellGradePass_actual`), the passage through `Wᵛ` the
  genuine mate of the passage through `W` (`cellGradePass_mate`);
* `cellGradeE_letterNatural`, `cellGradeRF_mulNatural`, `cellGradeRF_unitNatural`: the projection, the product and the
  unit of the code of each probe pass the square of its chain through each letter;
* `cellGradeCable_letterNatural`: the joint crossing cabled over the two squares is the identity through each letter;
* `cellGradeHost_eNatural`, `cellGradeHost_mulNatural`, `cellGradeHost_unitNatural`: **the grade code passes each
  letter**.

At the cell of a support pair (`RNatCell`), on the word of the squares of the two probes over the alphabet of the
cell: `gradeLetterPass` with `gradeLetterPass_actual`, `gradeLetterPass_natE`, `gradeLetterPass_natMul`,
`gradeLetterPass_natUnit` and `gradeLetterPass_mate`, for the projection, the unscaled product and the unscaled unit
of the grade code (`gradeCode_unitFlip`: the unit flip).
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
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LP " k:max c:max => (((ExtC).side k).letterPassage c)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SQ " k:max c:max => ((((ExtC).side k).letterPassage c).tensorLeft
  (((ExtC).side k).letterPassage c))

without_info_trees
open scoped RNatCell.Notation.GE

without_info_trees
open scoped RNatCell.Notation.RF

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "GP" => cellGradePass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

without_info_trees
open scoped RNatCell.Notation.TW_2

without_info_trees
open scoped RNatCell.Notation.XG

without_info_trees
open scoped RNatCell.Notation.CC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "GHC" => cellGradeHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw hVe hpe hVz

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

/-! ### The chains of the two probes through the letters -/

set_option maxHeartbeats 4000000 in
/-- The chain of the probe of each shore through each letter is natural for its product. -/
theorem cellProbe_mulNatural (k c : Bool) : ((LP k c)).MulNatural ((ExtC).side k).probe := by
  cases c
  · exact (Alpha.side_laws (ExtC) k).mulW
  · exact (Alpha.side_laws (ExtC) k).mulWd

set_option maxHeartbeats 4000000 in
/-- The chain of the probe of each shore through each letter flips its unit. -/
theorem cellProbe_unitFlip (k c : Bool) : ((LP k c)).UnitFlip ((ExtC).side k).probe := by
  cases c
  · exact (Alpha.side_laws (ExtC) k).unitW
  · exact (Alpha.side_laws (ExtC) k).unitWd

set_option maxHeartbeats 4000000 in
/-- The chain of the probe of each shore through each letter is actual. -/
theorem cellProbe_letterActual (k c : Bool) : ((LP k c)).map ∈ (EActC).actual := by
  cases c
  · exact ((ExtC).side k).toW_actual
  · exact ((ExtC).side k).toWd_actual

/-! ### The code of each probe passes the square of its chain -/

set_option maxHeartbeats 8000000 in
/-- **The code projection of each probe on its square passes the square of its chain through each letter.** -/
theorem cellGradeE_letterNatural (k c : Bool) : ObjNatural ((SQ k c)) ((SQ k c)) ((GE) k) :=
  (ObjNatural.whiskerLeft ((LP k c)) (ObjNatural.rightUnitor_inv ((LP k c)))).comp
    ((cellCodeProj_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      k c).comp (ObjNatural.whiskerLeft ((LP k c)) (ObjNatural.rightUnitor ((LP k c)))))

set_option maxHeartbeats 8000000 in
/-- **The product of the code of each probe passes the square of its chain through each letter.** -/
theorem cellGradeRF_mulNatural (k c : Bool) :
    ObjNatural (((SQ k c)).tensorLeft ((SQ k c))) ((SQ k c)) ((RF) k).mul := by
  have hE := cellGradeE_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw k c
  have hm := cellProbe_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw k c
  have hu := cellProbe_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw k c
  cases k
  · exact objNatural_smul_of _ (probeCode_mul_objNatural _ _ hm hu hE)
  · exact objNatural_smul_of _ (probeCode_mul_objNatural _ _ hm hu hE)

set_option maxHeartbeats 8000000 in
/-- **The unit of the code of each probe is flipped by the square of its chain through each letter.** -/
theorem cellGradeRF_unitNatural (k c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtC).letter c)) ((SQ k c)) ((RF) k).unit := by
  have hm := cellProbe_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw k c
  have hu := cellProbe_unitFlip M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw k c
  cases k
  · exact objNatural_smul_of _ (probeCode_cup_objNatural _ _ hm hu)
  · exact objNatural_smul_of _ (probeCode_cup_objNatural _ _ hm hu)

/-! ### The passage of the squares of the two probes through a letter -/

/-- **The passage of the squares of the two probes through a letter** (Lemma 15.17): `(P_R P_R)(P_L P_L)` passed factor
after factor by the chains of the two probes. -/
def cellGradePass (c : Bool) :
    Passage (EDagC) ((((ExtC).side true).probe.obj ⊗ ((ExtC).side true).probe.obj) ⊗
      (((ExtC).side false).probe.obj ⊗ ((ExtC).side false).probe.obj)) ((ExtC).letter c) :=
  ((SQ true c)).tensorLeft ((SQ false c))

set_option maxHeartbeats 4000000 in
/-- **The passage of the squares through each letter is actual.** -/
theorem cellGradePass_actual (c : Bool) : ((GP) c).map ∈ (EActC).actual := by
  have h := cellProbe_letterActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw
  exact ChainData.tensorLeft_actual (ChainData.tensorLeft_actual (h true c) (h true c))
    (ChainData.tensorLeft_actual (h false c) (h false c))

set_option maxHeartbeats 4000000 in
/-- **The passage of the squares through `Wᵛ` is the genuine mate of the passage through `W`** (for Lemma 15.17). -/
theorem cellGradePass_mate : CupPasses (ExtC).cup ((GP) false) ((GP) true) := by
  have h := fun k => (Alpha.side_laws (ExtC) k).mate
  exact cupPasses_tensorLeft (cupPasses_tensorLeft (h true) (h true))
    (cupPasses_tensorLeft (h false) (h false))

/-! ### The grade code passes each letter -/

without_info_trees
variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

set_option maxHeartbeats 8000000 in
/-- **The joint crossing cabled over the two squares is the identity through each letter** (for Lemma 15.17). -/
theorem cellGradeCable_letterNatural (c : Bool) :
    ObjNatural (((SQ false c)).tensorLeft ((SQ true c))) (((SQ true c)).tensorLeft ((SQ false c))) (XG).map := by
  have h₁ := cellLastCross_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz c
  have h₂ := objNatural_cable_map (G₁ := (TW).passage) (G₂ := (TW).passage) h₁ h₁
  exact objNatural_tensorLeft_map (G₁ := (TW).passage₂) (G₂ := (TW).passage₂) h₂ h₂

set_option maxHeartbeats 8000000 in
/-- **The projection of the grade code passes the squares through each letter.** -/
theorem cellGradeHost_eNatural (c : Bool) : ObjNatural ((GP) c) ((GP) c) (GHC).e :=
  ObjNatural.tensor
    (cellGradeE_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw true c)
    (cellGradeE_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw false c)

set_option maxHeartbeats 8000000 in
/-- **The product of the grade code passes the squares through each letter** (for Lemma 15.17). -/
theorem cellGradeHost_mulNatural (c : Bool) : ObjNatural (((GP) c).tensorLeft ((GP) c)) ((GP) c) (GHC).mul :=
  RangeFrobenius.twistedMul_natural ((RF) true) ((RF) false) (CC)
    (cellGradeE_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw true c)
    (cellGradeE_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw false c)
    (cellGradeRF_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw true c)
    (cellGradeRF_mulNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw false c)
    (cellGradeCable_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw hVe hpe hVz c)

set_option maxHeartbeats 8000000 in
/-- **The unit of the grade code is flipped by the squares through each letter.** -/
theorem cellGradeHost_unitNatural (c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtC).letter c)) ((GP) c) (GHC).unit :=
  RangeFrobenius.twistedUnit_natural ((RF) true) ((RF) false)
    (cellGradeRF_unitNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw true c)
    (cellGradeRF_unitNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw false c)

/-! ### The passages of the word of the grade code at the cell of a support pair -/

namespace RNatCell


without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.GH

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "GPY" => cellGradePass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

without_info_trees
variable (Y : RNatCell S C finite)

set_option maxHeartbeats 8000000 in
/-- **The passage of the word of the squares of the two probes through a letter** (Lemma 15.17): through `W`
(`false`) and `Wᵛ` (`true`), on the reading of the word of the grade code. -/
def gradeLetterPass (c : Bool) : Passage (EDagY) (Detectors.Alpha.aread (LObjY) Y.gradeWord) ((ExtCY).letter c) :=
  (GPY) c

set_option maxHeartbeats 8000000 in
/-- **The passage of the word of the grade code through each letter is actual.** -/
theorem gradeLetterPass_actual (c : Bool) : (Y.gradeLetterPass c).map ∈ (EActY).actual :=
  cellGradePass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c

set_option maxHeartbeats 8000000 in
/-- **The passage of the word of the grade code keeps its projection.** -/
theorem gradeLetterPass_natE (c : Bool) : ObjNatural (Y.gradeLetterPass c) (Y.gradeLetterPass c) Y.gradeCode.e.hom :=
  RangeFrobenius.toAWords_e_natural Y.gradeWord (GH) (Y.gradeLetterPass c)
    (cellGradeHost_eNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c)

set_option maxHeartbeats 8000000 in
/-- **The passage of the word of the grade code passes its unscaled product**, passing the two factors in turn. -/
theorem gradeLetterPass_natMul (c : Bool) :
    ObjNatural ((Y.gradeLetterPass c).tensorLeft (Y.gradeLetterPass c)) (Y.gradeLetterPass c) Y.gradeMul₀.hom :=
  RangeFrobenius.toAWords_mul_natural Y.gradeWord (GH) (Y.gradeLetterPass c) Y.gradeScale⁻¹
    (objNatural_smul_of _ (cellGradeHost_mulNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c))

set_option maxHeartbeats 8000000 in
/-- **The unit flip of the grade code**: the passage of its word through each letter flips its unscaled unit. -/
theorem gradeCode_unitFlip (c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtCY).letter c)) (Y.gradeLetterPass c) Y.gradeUnit₀.hom :=
  RangeFrobenius.toAWords_unit_natural Y.gradeWord (GH) (Y.gradeLetterPass c) Y.gradeScale
    (objNatural_smul_of _ (cellGradeHost_unitNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c))

set_option maxHeartbeats 8000000 in
/-- The unit flip of the grade code in the form of the passages of a word through the letters. -/
theorem gradeLetterPass_natUnit (c : Bool) :
    (Y.gradeUnit₀.hom ▷ (ExtCY).letter c) ≫ (Y.gradeLetterPass c).map =
      (λ_ ((ExtCY).letter c)).hom ≫ (ρ_ ((ExtCY).letter c)).inv ≫ ((ExtCY).letter c ◁ Y.gradeUnit₀.hom) :=
  (Y.gradeCode_unitFlip c).trans (Category.assoc _ _ _)

set_option maxHeartbeats 8000000 in
/-- **The passage of the word of the grade code through `Wᵛ` is the genuine mate of the passage through `W`.** -/
theorem gradeLetterPass_mate : CupPasses (ExtCY).cup (Y.gradeLetterPass false) (Y.gradeLetterPass true) :=
  cellGradePass_mate Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end RNatCell

end SymPlGH.Evaluation.Odd.Record
