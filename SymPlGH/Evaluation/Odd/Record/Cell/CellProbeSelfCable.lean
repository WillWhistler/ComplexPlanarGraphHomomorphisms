module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRangeCross
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostWireCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeRule
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the host through the word of the two probes passes the realization (Section 15)

Lemma 15.16 (the range projection of an actual isometry fixing a nonzero transparent state
passes the probe), Lemmas 15.16 and 15.17 (the
passage of the pair through the third letter).

At the cell of the last pair of slots, for the word `w = P_t P_f` of the two probes and its realization `ι_w` in the
wire:

* `probeWord_rule`, `hostCable_probeWord_rule`: **the range projection `ι_wᴴ ι_w` passes the cable of each probe and
  of the host through the realization word** (Lemma 15.16 at the product of the units of the two probes, which the
  cables pass literally);
* `cellHostWireCable_relates`: the passage of the host through the host (`cellHostWireCable`) is related to the cable
  of the host through the realization of `w`;
* `cellJPair3_eq_wireCross`, `jMul₀_eq_wireCross`: `cellJPair3_eq_pairCross` and `jMul₀_eq_pairCross` at the
  passage of the host through the host.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

/-- **A cable passed by the range projection of an isometry is related to its compression**:
`(A ◁ r) c = ((A ◁ r) c (r^* ▷ A)) (r ▷ A)` when `(A ◁ r^* r) c = c (r^* r ▷ A)` and `r r^* = 1`. -/
theorem relates_compress_of_rule {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A P Z : 𝒞} (r : P ⟶ Z)
    (r' : Z ⟶ P) (c : A ⊗ Z ⟶ Z ⊗ A) (hr : r ≫ r' = 𝟙 P) (hrule : (A ◁ (r' ≫ r)) ≫ c = c ≫ ((r' ≫ r) ▷ A)) :
    (A ◁ r) ≫ c = ((A ◁ r) ≫ c ≫ (r' ▷ A)) ≫ (r ▷ A) := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← hrule, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% hr]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : Chains.ChainData d act} {L : Type}
  (A : Realized D L)

/-- **The realized product state of a word of two letters is passed literally by a cable** when the realized states
of the two letters are. -/
theorem transparent_rstate_pair {X : C} (q : ∀ b, Passage d X (D.letter b)) (a b : L)
    (ha : (D.cablePassage q (A.word a)).Transparent (A.σ a ≫ A.ι a))
    (hb : (D.cablePassage q (A.word b)).Transparent (A.σ b ≫ A.ι b)) :
    (D.cablePassage q (A.rword (FreeMonoidalCategory.of a ⊗ FreeMonoidalCategory.of b))).Transparent
      (A.rstate (FreeMonoidalCategory.of a ⊗ FreeMonoidalCategory.of b) ≫
        A.rincl (FreeMonoidalCategory.of a ⊗ FreeMonoidalCategory.of b)) := by
  have h := (D.relates_append q (A.word a) (A.word b)).inv.transparent (Passage.transparent_cable ha hb)
  have e : A.rstate (FreeMonoidalCategory.of a ⊗ FreeMonoidalCategory.of b) ≫
      A.rincl (FreeMonoidalCategory.of a ⊗ FreeMonoidalCategory.of b) =
      ((λ_ (𝟙_ C)).inv ≫ ((A.σ a ≫ A.ι a) ⊗ₘ (A.σ b ≫ A.ι b))) ≫ (D.appendIso (A.word a) (A.word b)).inv := by
    change ((λ_ (𝟙_ C)).inv ≫ (A.σ a ⊗ₘ A.σ b)) ≫ ((A.ι a ⊗ₘ A.ι b) ≫ (D.appendIso _ _).inv) = _
    rw [Category.assoc, ← Category.assoc (A.σ a ⊗ₘ A.σ b), tensorHom_comp_tensorHom, Category.assoc]
  rw [e]
  exact h

/-- A vanishing realized product state forces the identity of the unit to vanish. -/
theorem unit_id_zero_of_rstate (w : FreeMonoidalCategory L) (h : A.rstate w ≫ A.rincl w = 0) :
    𝟙 (𝟙_ C) = 0 := by
  rw [← A.rstate_retract w, h, Limits.zero_comp]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Corner


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.JUnit

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.LPs

without_info_trees
open scoped Notation.QP

without_info_trees
open scoped Notation.VLL

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFix

without_info_trees
open scoped Notation.PLaw

without_info_trees
open scoped Notation.PFam_2

without_info_trees
open scoped Notation.PLL

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped RNatCell.Notation.T0c

without_info_trees
open scoped Notation.QQ

without_info_trees
open scoped Notation.matC

without_info_trees
open scoped Notation.AlphC

without_info_trees
open scoped Notation.AlphP

without_info_trees
open scoped Notation.PWc

without_info_trees
open scoped Notation.CabQ

without_info_trees
open scoped Notation.JPass

without_info_trees
open scoped Notation.TPW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "rW" => (AlphC).rincl (PWc)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HWC" => cellHostWireCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The passage of a vacuum lift through a probe -/

/-! ### The total-zero lifts and the range `J′` -/

/-- **The product state of the word of the two probes, realized, is passed literally by the cable of each probe**
(Lemma 15.16: the units of the probes, realized, are passed literally by the chains). -/
theorem probeWord_state_transparent (k : Bool) :
    ((ExtC).probeWordPassage ((ExtC).side k) (TPW)).Transparent ((AlphC).rstate (PWc) ≫ (rW)) := by
  have ht := (Hut) k true
  have hf := (Hut) k false
  have h := Detectors.Alpha.Realized.transparent_rstate_pair (AlphC) ((ExtC).side k).letterPassage
    (Sum.inr (Sum.inl true)) (Sum.inr (Sum.inl false)) ht hf
  exact h

/-- **(Lemma 15.16) at the realization of the word of the two probes**: the range projection `ι_wᴴ ι_w` passes the cable
of each probe through the realization word. -/
theorem probeWord_rule (k : Bool) :
    Passage.CarrierNatural ((ExtC).cablePassage ((ExtC).side k).letterPassage (TPW))
      ((ExtC).cablePassage ((ExtC).side k).letterPassage (TPW)) ((EDagC).adjoint (rW) ≫ (rW)) := by
  by_cases hy : (AlphC).rstate (PWc) ≫ (rW) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.Realized.unit_id_zero_of_rstate (AlphC) (PWc) hy)
  have ha := (AlphC).rincl_actual (PWc)
  have hi := (AlphC).rincl_iso (PWc)
  have hT := probeWord_state_transparent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw k
  cases k
  · have e := cellProbeRule_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw (rW) ha hi _ hT hy
    exact e
  · have e := cellProbeRule_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw (rW) ha hi _ hT hy
    exact e

/-- **The range projection of the realization of `P_t P_f` passes the cable of the host through the realization
word** (Lemma 15.16 at both probes, cabled). -/
theorem hostCable_probeWord_rule :
    ((Co) ◁ ((EDagC).adjoint (rW) ≫ (rW))) ≫ (CabQ).map =
      (CabQ).map ≫ (((EDagC).adjoint (rW) ≫ (rW)) ▷ (Co)) :=
  (ExtC).carrierNatural_cable_tensorLeft _ _
    (probeWord_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (probeWord_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)

/-- **The passage of the host through the host is related to the cable of the host through the realization of
`P_t P_f`** (Section 15). -/
theorem cellHostWireCable_relates : ((Co) ◁ (rW)) ≫ (CabQ).map = (HWC) ≫ ((rW) ▷ (Co)) :=
  relates_compress_of_rule (rW) ((EDagC).adjoint (rW)) (CabQ).map ((AlphC).rincl_iso (PWc))
    (hostCable_probeWord_rule M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)

/-- **After `T₀`, the passage `r_(J,C)` of `X_t ⊗ X_f` through the third letter is the crossing of the pair by the
passage of the host through the host** (Lemma 15.17). -/
theorem cellJPair3_eq_wireCross :
    ((T0c) ▷ (Co)) ≫ ((α_ (Co) (Co) (Co)).hom ≫ ((Co) ◁ (HWC)) ≫ (α_ (Co) (Co) (Co)).inv ≫ ((HWC) ▷ (Co)) ≫
      (α_ (Co) (Co) (Co)).hom) =
      cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz :=
  cellJPair3_eq_pairCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz
    (cellHostWireCable_relates M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw)

end Corner

namespace RNatCell


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.LamY

without_info_trees
open scoped Notation.T0Y_2

without_info_trees
open scoped Notation.HostJY

without_info_trees
open scoped Notation.CoY

without_info_trees
open scoped Notation.PWY

without_info_trees
open scoped Notation.PWcY

without_info_trees
open scoped Notation.QPY

without_info_trees
open scoped Notation.ΛW

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.MW

without_info_trees
open scoped Notation.gW

without_info_trees
open scoped Notation.HWCY

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SwY" => (InducedCategory.homMk (HWCY) : PWY ⊗ PWY ⟶ PWY ⊗ PWY)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
