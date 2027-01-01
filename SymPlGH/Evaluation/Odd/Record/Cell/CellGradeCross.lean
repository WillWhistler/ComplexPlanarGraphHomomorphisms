module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeProduct
public import SymPlGH.Evaluation.Odd.Fine.MixedCodeCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code projections of the two probes pass the joint crossing at the cell (Section 15)

Lemma 15.16 (the middle interchange keeps the positions; the joint crossing `C` at the cell with `e`-corner
`e F(τ)`), Lemma 15.17 (the middle interchange of the two factor products of the grades).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the words with the projection letters,
with the corner data `hVe`, `hpe`, `hVz` of the cell:

* `cellGradeE_hom_false`, `cellGradeE_hom_true`: the code projection of each probe on its square reads as the descent
  of the cut code projection of the two letters of its shore;
* `cellIncA_code`, `cellIncB_code`: **on the corners `e calA`, `e calD` on both letters, the code projections of the two
  probes are the cuts of the opened code projections** (`probeFineIncl_descend₂`);
* `cellTau_codeL`, `cellTau_codeR`: the cut code projections pass the cable of the corner crossing over their pairs
  (`shoreCutTwist_codeLeft`, `shoreCutTwist_codeRight`);
* `cellLastCross_codeL`, `cellLastCross_codeR`: **the code projection of the left probe passes the cable of the joint
  crossing over its pair, and that of the mirror probe the cable of its adjoint** (`natural_slotPP`,
  `natural_slotQQ`).
-/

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

open scoped Notation.Pre Notation.ExtC RNatCell.Notation.EDagC RNatCell.Notation.QC RNatCell.Notation.GE

set_option hygiene false in
local notation "XL" => (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).probe

set_option hygiene false in
local notation "XR" => (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).probe

/-! ### The code projections on the squares as descents -/

/-- Conjugating by the right unitor of the second letter twice is the identity. -/
private theorem whisker_rho_cancel {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {X : 𝒞} (f : X ⊗ X ⟶ X ⊗ X) :
    (X ◁ (ρ_ X).inv) ≫ ((X ◁ (ρ_ X).hom) ≫ f ≫ (X ◁ (ρ_ X).inv)) ≫ (X ◁ (ρ_ X).hom) = f := by
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Category.comp_id]

set_option maxHeartbeats 4000000 in
/-- **The code projection of the left probe on its square reads as the descent of the cut code projection** of the
two letters of the left shore. -/
theorem cellGradeE_hom_false : (GE false).hom = (XL).descend₂ ((XL).letters₂ ((QC) false)) := by
  have e := cellCodeProj_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have h := (congrArg (fun g => (((ExtC).side false).probe.obj ◁ (ρ_ ((ExtC).side false).probe.obj).inv) ≫ g ≫
    (((ExtC).side false).probe.obj ◁ (ρ_ ((ExtC).side false).probe.obj).hom)) e).trans (whisker_rho_cancel _)
  exact congrArg InducedCategory.Hom.hom h

/-! ### The code projections on the corners -/

/-- **The cut of a pair map intertwines its adjoint with the inclusion of the cut on both letters.** -/
theorem pairCut_adjoint_intertwine {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {n : ℕ}
    {sort : Fin (n + 2) → σ'} {k : ℕ} (R : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
    (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg) {Y : Type} [Fintype Y] [DecidableEq Y]
    (Pc : F.Carrier Y) (pP : CPass R V' Pc) (pPP : CPass R V' (Pc.tensor Pc))
    {Dc : BimCat (cornerRefFrobenius hV')} (ι : Dc ⟶ FO R hV' hp' Pc pP) {z : 𝟙_ _ ⟶ 𝟙_ _}
    (iso : ι ≫ BimCat.adj ι = 𝟙 Dc) (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV' hp' Pc pP))
    (pF : UnitCommutes z (FO R hV' hp' Pc pP)) {A : Matrix (Y × Y) (Y × Y) ℂ}
    (hA : CodeFamily.Carrier.Hom (Pc.tensor Pc) (Pc.tensor Pc) A) :
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV')).adjoint (pairCut R hV' hp' Pc pP pPP ι hA) ≫ (ι ⊗ₘ ι) =
      (ι ⊗ₘ ι) ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV')).adjoint (pairMap R hV' hp' Pc pP pPP hA) := by
  have h1 := pairMap_cut R hV' hp' Pc pP pPP ι iso range pF hA.adjoint
  change BimCat.adj (pairCut R hV' hp' Pc pP pPP ι hA) ≫ (ι ⊗ₘ ι) =
    (ι ⊗ₘ ι) ≫ BimCat.adj (pairMap R hV' hp' Pc pP pPP hA)
  rw [adj_pairCut, adj_pairMap]
  unfold pairCut
  simpa only [Category.assoc] using h1

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.XC_2 RNatCell.Notation.IA

set_option hygiene false in
local notation "SAc" => M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz

set_option hygiene false in
local notation "SDc" => M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz

set_option hygiene false in
local notation "PMapL" => pairMap O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
  (M.codeProj_outerHom d)

set_option hygiene false in
local notation "GL" => (((SAc).j ⊗ₘ (SAc).j) ≫ PMapL ≫ (BimCat.adj (SAc).j ⊗ₘ BimCat.adj (SAc).j))

set_option maxHeartbeats 8000000 in
/-- **On the corner `e calA` on both letters, the code projection of the left probe is the cut of the opened code
projection of `D_L`** (Lemma 15.16; `probeFineIncl_descend₂`). -/
theorem cellIncA_code : ((IA) ⊗ₘ (IA)) ≫ (GE false).hom = (GL) ≫ ((IA) ⊗ₘ (IA)) := by
  have hZe := M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀)
  have hDe := Detectors.Alpha.unitCommutes_of_isometry (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.k (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.kiso hZe
  have hPe : UnitCommutes (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) (XL).P := by
    have h := (XC).e_P_hom
    change lact (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).hom _ = ract (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw).hom _ at h
    rw [cellPosE_hom] at h
    exact h
  have hgh := pairCut_adjoint_intertwine O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.k (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.kiso
    (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.krange (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.hpA
    (M.codeProj_outerHom d)
  rw [cellGradeE_hom_false]
  exact probeFineIncl_descend₂ (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz) hDe hPe hZe
    (cellCodeCut_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false) hgh

set_option maxHeartbeats 8000000 in
/-- **The cut code projection of `D_L` on the corner passes the cable of the corner crossing over its pair.** -/
theorem cellTau_codeL :
    ((GL) ▷ (SDc).E) ≫ passCable (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)
        (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) =
      passCable (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)
        (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) ≫ ((SDc).E ◁ (GL)) :=
  M.shoreCutTwist_codeLeft d O hV hp pDL pDR (M.outerFamily.slotAt O.sort true r₀)
    (M.outerFamily.slotAt O.sort false l₀) pAR pL1 pLv pAL pR1 pRv (M.outerFamily.sort_slotAt true r₀)
    (M.outerFamily.sort_slotAt false l₀) (SAc) (SDc)
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)

/-! ### The code projection of the left probe passes the joint crossing -/

set_option maxHeartbeats 4000000 in
/-- The code projection of the left probe on its square is natural for the passage of the square through `W`. -/
theorem cellGradeE_natural_false :
    ObjNatural ((ExtC).R.tensorLeft (ExtC).R) ((ExtC).R.tensorLeft (ExtC).R) (GE false) :=
  (ObjNatural.whiskerLeft (ExtC).R (ObjNatural.rightUnitor_inv (ExtC).R)).comp
    ((cellCodeProj_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      false false).comp (ObjNatural.whiskerLeft (ExtC).R (ObjNatural.rightUnitor (ExtC).R)))

set_option hygiene false in
local notation "CX" => (XC).jointCrossing

set_option maxHeartbeats 8000000 in
/-- **The code projection of the left probe passes the joint crossing cabled over its square** (Lemma 15.16).
-/
theorem cellLastCross_codeL :
    ((GE false) ▷ (ExtC).Q.obj) ≫ ((CX).passage.tensorLeft (CX).passage).map =
      ((CX).passage.tensorLeft (CX).passage).map ≫ ((ExtC).Q.obj ◁ (GE false)) :=
  JointCrossing.natural_slotPP (CX) (XC) (XC).crossing_corner
    (cellGradeE_natural_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellIncA_code M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
    (cellTau_codeL M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ hVe hpe hVz)

/-! ### The code projection of the mirror probe passes the adjoint of the joint crossing -/

set_option maxHeartbeats 4000000 in
/-- **The code projection of the mirror probe on its square reads as the descent of the cut code projection** of the
two letters of the mirror shore. -/
theorem cellGradeE_hom_true : (GE true).hom = (XR).descend₂ ((XR).letters₂ ((QC) true)) := by
  have e := cellCodeProj_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have h := (congrArg (fun g => (((ExtC).side true).probe.obj ◁ (ρ_ ((ExtC).side true).probe.obj).inv) ≫ g ≫
    (((ExtC).side true).probe.obj ◁ (ρ_ ((ExtC).side true).probe.obj).hom)) e).trans (whisker_rho_cancel _)
  exact congrArg InducedCategory.Hom.hom h

open scoped RNatCell.Notation.IB

set_option hygiene false in
local notation "PMapR" => pairMap O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
  (M.rightCodeProj_hom d)

set_option hygiene false in
local notation "GR" => (((SDc).j ⊗ₘ (SDc).j) ≫ PMapR ≫ (BimCat.adj (SDc).j ⊗ₘ BimCat.adj (SDc).j))

set_option maxHeartbeats 8000000 in
/-- **On the corner `e calD` on both letters, the code projection of the mirror probe is the cut of the opened
conjugate code projection of `D_R`** (Lemma 15.16; `probeFineIncl_descend₂`). -/
theorem cellIncB_code : ((IB) ⊗ₘ (IB)) ≫ (GE true).hom = (GR) ≫ ((IB) ⊗ₘ (IB)) := by
  have hZe := M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀)
  have hDe := Detectors.Alpha.unitCommutes_of_isometry (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.k (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.kiso hZe
  have hPe : UnitCommutes (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) (XR).P := by
    have h := (XC).e_Q_hom
    change lact (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).hom _ = ract (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw).hom _ at h
    rw [cellPosE_hom] at h
    exact h
  have hgh := pairCut_adjoint_intertwine O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.k (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.kiso
    (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.krange (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.hpA
    (M.rightCodeProj_hom d)
  rw [cellGradeE_hom_true]
  exact probeFineIncl_descend₂ (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz) hDe hPe hZe
    (cellCodeCut_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true) hgh

set_option maxHeartbeats 8000000 in
/-- **The cut conjugate code projection of `D_R` on the corner passes the cable of the adjoint corner crossing over
its pair.** -/
theorem cellTau_codeR :
    ((GR) ▷ (SAc).E) ≫ passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz))
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)) =
      passCable ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz))
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
          (cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)) ≫ ((SAc).E ◁ (GR)) :=
  M.shoreCutTwist_codeRight d O hV hp pDL pDR (M.outerFamily.slotAt O.sort true r₀)
    (M.outerFamily.slotAt O.sort false l₀) pAR pL1 pLv pAL pR1 pRv (M.outerFamily.sort_slotAt true r₀)
    (M.outerFamily.sort_slotAt false l₀) (SAc) (SDc)
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)

set_option maxHeartbeats 4000000 in
/-- The code projection of the mirror probe on its square is natural for the passage of the square through `W`. -/
theorem cellGradeE_natural_true :
    ObjNatural ((ExtC).S.tensorLeft (ExtC).S) ((ExtC).S.tensorLeft (ExtC).S) (GE true) :=
  (ObjNatural.whiskerLeft (ExtC).S (ObjNatural.rightUnitor_inv (ExtC).S)).comp
    ((cellCodeProj_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      true false).comp (ObjNatural.whiskerLeft (ExtC).S (ObjNatural.rightUnitor (ExtC).S)))

set_option maxHeartbeats 8000000 in
/-- **The code projection of the mirror probe passes the adjoint of the joint crossing cabled over its square**
(Lemma 15.16). -/
theorem cellLastCross_codeR :
    ((GE true) ▷ (ExtC).P.obj) ≫ ((CX).adjPassage.tensorLeft (CX).adjPassage).map =
      ((CX).adjPassage.tensorLeft (CX).adjPassage).map ≫ ((ExtC).P.obj ◁ (GE true)) :=
  JointCrossing.natural_slotQQ (CX) (XC) (XC).crossing_corner
    (cellGradeE_natural_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)
    (cellIncB_code M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
    (cellTau_codeR M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ hVe hpe hVz)

/-! ### The joint crossing cabled over both squares -/

set_option hygiene false in
local notation "XX" => ((CX).passage.cable (CX).passage).tensorLeft ((CX).passage.cable (CX).passage)

set_option maxHeartbeats 8000000 in
/-- **The code projection of the left probe passes the joint crossing cabled over both squares.** -/
theorem cellCross_codeL :
    ((GE false) ▷ ((ExtC).Q.obj ⊗ (ExtC).Q.obj)) ≫ (XX).map =
      (XX).map ≫ (((ExtC).Q.obj ⊗ (ExtC).Q.obj) ◁ (GE false)) := by
  rw [tensorLeft_cable_map]
  exact Passage.cable_comm _ _ _
    (cellLastCross_codeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellLastCross_codeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)

set_option maxHeartbeats 8000000 in
/-- **The code projection of the mirror probe passes the passage of the left probe through its square**, the joint
crossing cabled over the square of the mirror probe. -/
theorem cellCable_codeR :
    ((ExtC).P.obj ◁ (GE true)) ≫ ((CX).passage.cable (CX).passage).map =
      ((CX).passage.cable (CX).passage).map ≫ ((GE true) ▷ (ExtC).P.obj) := by
  have hc := cellLastCross_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz
  have hy' : (EDagC).adjoint ((CX).passage.cable (CX).passage).map =
      ((CX).adjPassage.tensorLeft (CX).adjPassage).map :=
    adjoint_mateCable (CX).C (CX).C
  rw [← hy'] at hc
  have u1 := ((CX).passage.cable (CX).passage).unitary_left
  have u2 := ((CX).passage.cable (CX).passage).unitary_right
  calc _ = (((CX).passage.cable (CX).passage).map ≫ (EDagC).adjoint ((CX).passage.cable (CX).passage).map) ≫
          ((ExtC).P.obj ◁ (GE true)) ≫ ((CX).passage.cable (CX).passage).map := by
        rw [u1, Category.id_comp]
        rfl
    _ = ((CX).passage.cable (CX).passage).map ≫
          (((EDagC).adjoint ((CX).passage.cable (CX).passage).map ≫ ((ExtC).P.obj ◁ (GE true))) ≫
            ((CX).passage.cable (CX).passage).map) := by
        simp only [Category.assoc]
    _ = ((CX).passage.cable (CX).passage).map ≫
          ((((GE true) ▷ (ExtC).P.obj) ≫ (EDagC).adjoint ((CX).passage.cable (CX).passage).map) ≫
            ((CX).passage.cable (CX).passage).map) :=
        congrArg (fun f => ((CX).passage.cable (CX).passage).map ≫ (f ≫ ((CX).passage.cable (CX).passage).map))
          hc.symm
    _ = _ := by
        have u2' := congrArg (fun f => ((CX).passage.cable (CX).passage).map ≫ ((GE true) ▷ (ExtC).P.obj) ≫ f) u2
        rw [Category.assoc]
        exact u2'.trans (congrArg (fun f => ((CX).passage.cable (CX).passage).map ≫ f)
          (Category.comp_id ((GE true) ▷ (ExtC).P.obj)))

set_option maxHeartbeats 8000000 in
/-- **The code projection of the mirror probe passes the joint crossing cabled over both squares.** -/
theorem cellCross_codeR :
    (((ExtC).P.obj ⊗ (ExtC).P.obj) ◁ (GE true)) ≫ (XX).map =
      (XX).map ≫ ((GE true) ▷ ((ExtC).P.obj ⊗ (ExtC).P.obj)) :=
  Passage.tensorLeft_carrier_comm _ _ _
    (cellCable_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)
    (cellCable_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

end SymPlGH.Evaluation.Odd.Record
