module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotProbeVac
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSlotSpan
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedAll
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The vacuum lifts of the cell read only the slots of the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (preamble: the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum
projection), Lemma 15.16 (the lifts realized by their inclusions into the powers of the probes, each probe realized in
`Wᵛ W Wᵛ W` through the wire cut by the position of the slot of its own code), Lemma 15.17 (the vacua
of the two probes).

* `rangeProj_vac_comp`: a range projection compressed by a self-adjoint idempotent in front is the range projection
  of the composite;
* `realize_lift_shape`: the range projection of an inclusion into the first power of a realized probe, whose
  projection is `v ▷ 1`, is the realization of `v` beside the empty word, through the comparison of the words;
* `famLeftReal_vacProj_slot`, `famRightReal_vacProj_slot`: **the realized probe at a slot of `I` compressed by the
  vacuum of its probe reads only the slots `I`**;
* `liftProbeVac`, `liftVac_slotAct`, `copyTransport_liftVac_slotSpan`: the vacuum of the probe of a lift of the cell as
  a map of the words of all the shores; its transport reads only the slots of the cell;
* `realize_lift_id`, `copyTransport_lift_slotSpan`, `cellTransport_lift_slotSpan`: **the transport of the identity of
  each vacuum lift of the cell lies in the span of the readings of the slots of the cell beside matrices of the
  coordinates**, on the coordinates of the words of all the shores and on those of the cell.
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

section Shapes

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc] (d : MonoidalDagger Cc)

/-- **A range projection compressed by a self-adjoint idempotent in front is the range projection of the
composite.** -/
theorem rangeProj_vac_comp {A B Z : Cc} (v : A ⟶ A) (ι : A ⟶ B) (J : B ⟶ Z) (hv : d.adjoint v = v)
    (hvv : v ≫ v = v) :
    d.adjoint J ≫ (d.adjoint ι ≫ v ≫ ι) ≫ J = d.adjoint ((v ≫ ι) ≫ J) ≫ ((v ≫ ι) ≫ J) := by
  simp only [d.adjoint_comp, hv, Category.assoc]
  rw [reassoc_of% hvv]

/-- **The range projection of an inclusion into the first power of a realized probe** whose projection is `v ▷ Z` is
the realization `ιᴴ v ι` of `v` beside `Z`, conjugated by the comparison `e` of the words. -/
theorem realize_lift_shape {X P A Z E : Cc} (incl : X ⟶ P ⊗ Z) (ιP : P ⟶ A) (e : A ⊗ Z ⟶ E) (v : P ⟶ P)
    (hproj : d.adjoint incl ≫ incl = v ▷ Z) :
    d.adjoint (incl ≫ (ιP ⊗ₘ 𝟙 Z) ≫ e) ≫ 𝟙 X ≫ (incl ≫ (ιP ⊗ₘ 𝟙 Z) ≫ e) =
      d.adjoint e ≫ ((d.adjoint ιP ≫ v ≫ ιP) ⊗ₘ 𝟙 Z) ≫ e := by
  have e1 : d.adjoint (incl ≫ (ιP ⊗ₘ 𝟙 Z) ≫ e) ≫ 𝟙 X ≫ (incl ≫ (ιP ⊗ₘ 𝟙 Z) ≫ e) =
      d.adjoint e ≫ (d.adjoint (ιP ⊗ₘ 𝟙 Z) ≫ (d.adjoint incl ≫ incl) ≫ (ιP ⊗ₘ 𝟙 Z)) ≫ e := by
    simp only [d.adjoint_comp, Category.assoc, Category.id_comp]
  rw [e1, hproj, SymPlGH.Tensor.Symmetry.adjoint_tensorHom', d.adjoint_id, ← tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]

end Shapes

section Family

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
  (I : ∀ s : Bool, Set (Fin (S.outer.slotCount O.sort s)))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false)) (hl₀ : l₀ ∈ I false)
  (r₀ : Fin (M.outerFamily.slotCount O.sort true)) (hr₀ : r₀ ∈ I true)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped RNatCell.Notation.PSA_2

set_option hygiene false in
local notation "RngM" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

set_option hygiene false in
local notation "ExtM" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

set_option hygiene false in
local notation "JRead" => jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
  pRv pDR

include l₀ hl₀ hr₀ c₀ in
set_option maxHeartbeats 800000 in
/-- **The realized probe of the left shore at the slot `r₀` of `I`, compressed by the vacuum of its probe, reads only
the slots `I`** (Lemmas 15.16 and 15.17): the range projection of `P₀ ι J`, `P₀` the vacuum of the probe, `ι`
the realization of the probe in `Wᵛ W Wᵛ W` and `J` the isometry of the word into its base word. -/
theorem famLeftReal_vacProj_slot :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint
        ((famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl r₀) ≫
          (famLeftReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
            r₀).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false])) ≫
        ((famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl r₀) ≫
          (famLeftReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
            r₀).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false]))) :
      @Quiver.Hom (ReadWords.Words (JRead)) _ _ _) ∈ (PSA).actual := by
  have hF := leftSideInputsSlot_sideRealize M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    I hw r₀ hr₀
  have hF' := (slotRangeActual_vacL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw d
    l₀ hl₀ r₀ hr₀).comp hF
  unfold RangeActual at hF'
  have h2 := ChainData.inlIncl_rangeProj (B := (Fm).toShores.read)
    (B' := ReadWords.projRead (act₀ := pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        C finite))
    (D₁ := (famCellInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
        c₀).chainData) _ _ _
    (X := ((famChains M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (.inl
        r₀)).probe.obj)
    (famProbeVacW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inl r₀) ≫
      InducedCategory.homMk (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)))
    (famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inl r₀) ≫
      (famLeftReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀).toReal.incl)
    (by exact ((congrArg (· ≫ _) (ReadWords.inlHom_comp _ _)).trans (Category.assoc _ _ _)).symm)
    ((RngM) ReadWords.ShoreLetter.Wd).j ((RngM) ReadWords.ShoreLetter.W).j
    ((RngM) ReadWords.ShoreLetter.Wd).j ((RngM) ReadWords.ShoreLetter.W).j
    (by exact Category.id_comp _) (by exact Category.id_comp _)
    (T := ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false])) rfl
  have key := ReadWords.rangeProj_mem_of _ _ ((RngM) (ReadWords.ShoreLetter.P (.inl r₀))).iso _ _ _ hF'
    (ReadWords.pairComparison_mem _ _ _)
  exact (congrArg (fun Z => (InducedCategory.homMk Z :
      @Quiver.Hom (ReadWords.Words (JRead)) _ _ _) ∈ (PSA).actual) h2).mpr key

include r₀ hr₀ hl₀ c₀ in
set_option maxHeartbeats 800000 in
/-- **The realized probe of the mirror shore at the slot `l₀` of `I`, compressed by the vacuum of its probe, reads
only the slots `I`** (Lemmas 15.16 and 15.17). -/
theorem famRightReal_vacProj_slot (hc : c₀.2 ∈ I true) :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint
        ((famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l₀) ≫
          (famRightReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
            l₀).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false])) ≫
        ((famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l₀) ≫
          (famRightReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
            l₀).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false]))) :
      @Quiver.Hom (ReadWords.Words (JRead)) _ _ _) ∈ (PSA).actual := by
  have hF := rightSideInputsSlot_sideRealize M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    I hw l₀ hl₀ c₀.2 hc
  have hF' := (slotRangeActual_vacR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I hw d
    l₀ hl₀ r₀ hr₀).comp hF
  unfold RangeActual at hF'
  have h2 := ChainData.inlIncl_rangeProj (B := (Fm).toShores.read)
    (B' := ReadWords.projRead (act₀ := pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        C finite))
    (D₁ := (famCellInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
        c₀).chainData) _ _ _
    (X := ((famChains M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (.inr
        l₀)).probe.obj)
    (famProbeVacW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (.inr l₀) ≫
      InducedCategory.homMk (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        pAR (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1)))
    (famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀ (.inr l₀) ≫
      (famRightReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀).toReal.incl)
    (by exact ((congrArg (· ≫ _) (ReadWords.inlHom_comp _ _)).trans (Category.assoc _ _ _)).symm)
    ((RngM) ReadWords.ShoreLetter.Wd).j ((RngM) ReadWords.ShoreLetter.W).j
    ((RngM) ReadWords.ShoreLetter.Wd).j ((RngM) ReadWords.ShoreLetter.W).j
    (by exact Category.id_comp _) (by exact Category.id_comp _)
    (T := ReadWords.extJ (fun a => ((RngM) a).j) ((ExtM).wordObj [true, false, true, false])) rfl
  have key := ReadWords.rangeProj_mem_of _ _ ((RngM) (ReadWords.ShoreLetter.P (.inr l₀))).iso _ _ _ hF'
    (ReadWords.pairComparison_mem _ _ _)
  exact (congrArg (fun Z => (InducedCategory.homMk Z :
      @Quiver.Hom (ReadWords.Words (JRead)) _ _ _) ∈ (PSA).actual) h2).mpr key

end Family
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FUnitY Notation.FVacY Notation.FVacEY Notation.FRngY
  Notation.FAlphY Notation.EDagY_cellCopy Notation.PSA Notation.CBaseY Notation.LObjY Notation.CTY

/-- The shore of the lift `x` of the cell. -/
abbrev liftSide (x : Bool) := cellLiftSide Y.M Y.O (cellPair₀ Y) x

/-- **The vacuum of the probe of the lift `x` of the cell**, as a map of the words of all the shores: the vacuum of the
probe of the shore of the lift (Lemmas 15.16 and 15.17). -/
def liftProbeVac (x : Bool) : copyProbe Y (liftSide Y x) ⟶ copyProbe Y (liftSide Y x) :=
  InducedCategory.homMk ((FVacEY) (liftSide Y x))

/-- The vacuum of the probe of a lift of the cell is self-adjoint. -/
theorem liftProbeVac_adjoint (x : Bool) :
    BimCat.bimMonoidalDagger.adjoint ((FVacEY) (liftSide Y x)).hom = ((FVacEY) (liftSide Y x)).hom :=
  congrArg (fun f => InducedCategory.Hom.hom f) (famVacE_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y)
    (liftSide Y x))

/-- The vacuum of the probe of a lift of the cell is idempotent. -/
theorem liftProbeVac_idem (x : Bool) :
    ((FVacEY) (liftSide Y x)).hom ≫ ((FVacEY) (liftSide Y x)).hom = ((FVacEY) (liftSide Y x)).hom :=
  congrArg (fun f => InducedCategory.Hom.hom f) (famVacE_idem Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y)
    (liftSide Y x))

/-- **The transport to the base words of the vacuum of the probe of the left lift of the cell reads only the slots of
the cell.** -/
theorem liftVac_slotActL :
    ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (liftProbeVac Y false).hom) ∈ (PSA).actual := by
  have h1 : (ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (liftProbeVac Y false).hom)).hom =
      BimCat.bimMonoidalDagger.adjoint
        ((((FVacEY) (.inl Y.lastSlotR)) ≫ ((FUnitY) (.inl Y.lastSlotR)).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        ((((FVacEY) (.inl Y.lastSlotR)) ≫
          ((FUnitY) (.inl Y.lastSlotR)).toReal.incl).hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) :=
    rangeProj_vac_comp BimCat.bimMonoidalDagger _ _ _ (liftProbeVac_adjoint Y false) (liftProbeVac_idem Y false)
  have hP := famLeftReal_vacProj_slot Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots (cellSlots Y) Y.hw
      Y.d Y.lastSlotL (Set.mem_singleton _) Y.lastSlotR (Set.mem_singleton _) (cellPair₀ Y)
  exact (congrArg (fun Z => Z ∈ (PSA).actual) (InducedCategory.hom_ext h1)).mpr hP

/-- **The transport to the base words of the vacuum of the probe of the mirror lift of the cell reads only the slots
of the cell.** -/
theorem liftVac_slotActR :
    ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (liftProbeVac Y true).hom) ∈ (PSA).actual := by
  have h1 : (ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (liftProbeVac Y true).hom)).hom =
      BimCat.bimMonoidalDagger.adjoint
        ((((FVacEY) (.inr Y.lastSlotL)) ≫ ((FUnitY) (.inr Y.lastSlotL)).toReal.incl).hom
          ≫ ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) ≫
        ((((FVacEY) (.inr Y.lastSlotL)) ≫
          ((FUnitY) (.inr Y.lastSlotL)).toReal.incl).hom ≫
          ReadWords.extJ (fun a => ((FRngY) a).j) ((FExtY).wordObj [true, false, true, false])) :=
    rangeProj_vac_comp BimCat.bimMonoidalDagger _ _ _ (liftProbeVac_adjoint Y true) (liftProbeVac_idem Y true)
  have hP := famRightReal_vacProj_slot Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots (cellSlots Y) Y.hw
      Y.d Y.lastSlotL (Set.mem_singleton _) Y.lastSlotR (Set.mem_singleton _) (cellPair₀ Y) (Set.mem_singleton _)
  exact (congrArg (fun Z => Z ∈ (PSA).actual) (InducedCategory.hom_ext h1)).mpr hP

open scoped Notation.FSidesY Notation.FObjY Notation.FBWY Notation.FWAY Notation.WL_2

set_option maxHeartbeats 800000 in
/-- **The realized identity of a vacuum lift of the cell** is the realized vacuum of its probe beside the empty word,
through the comparison of the words (Lemma 15.16: the lift realized by its inclusion into the first power of its probe,
whose projection is the vacuum beside the empty word). -/
theorem realize_lift_id (x : Bool) :
    (FAlphY).realize (InducedCategory.Hom.hom (𝟙 (copyLiftLetter Y x))) =
      ((FExtY).appendIso WL[x] []).hom ≫
        ((FAlphY).realize (liftProbeVac Y x).hom ⊗ₘ 𝟙 ((FExtY).wordObj [])) ≫
        ((FExtY).appendIso WL[x] []).inv := by
  have h1 : (EDagY).adjoint ((FVacY) (liftSide Y x)).incl ≫ ((FVacY) (liftSide Y x)).incl =
      (FVacEY) (liftSide Y x) ▷ 𝟙_ _ :=
    famVacLift_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d
      (cellPair₀ Y) (liftSide Y x)
  have h2 := realize_lift_shape (EDagY) ((FVacY) (liftSide Y x)).incl ((FUnitY) (liftSide Y x)).toReal.incl
    ((FExtY).appendIso WL[x] []).inv ((FVacEY) (liftSide Y x)) h1
  have h3 : (FAlphY).realize (InducedCategory.Hom.hom (𝟙 (copyLiftLetter Y x))) =
      (EDagY).adjoint (((FVacY) (liftSide Y x)).incl ≫ (((FUnitY) (liftSide Y x)).toReal.incl ⊗ₘ 𝟙 _) ≫
        ((FExtY).appendIso WL[x] []).inv) ≫ 𝟙 _ ≫
      (((FVacY) (liftSide Y x)).incl ≫ (((FUnitY) (liftSide Y x)).toReal.incl ⊗ₘ 𝟙 _) ≫
        ((FExtY).appendIso WL[x] []).inv) := rfl
  exact h3.trans (h2.trans (congrArg (· ≫ _) ((FExtY).appendIso_adjoint_inv _ _)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
