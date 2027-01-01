module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairAlphabet
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCross
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostVacuum
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two vacua at the cell of the last pair of slots as braided strands (Lemmas 15.16 and 15.17)

Lemma 15.16 (the joint crossing `C` of the two probes, the identity through `W` and `Wᵛ`),
Lemma 15.16 (the anchor rule), Lemma 15.17 (the realization of a lift at a pair of slots), Lemma 15.17
(`C_0 = A_0 ⊗_τ D_0`, special with the product `s^(1/2) m` and the unit `η / s^(1/2)`) and Lemma 15.16 (the passage
of the host through itself), Lemma 15.16.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`), with the corner data `hVe`, `hpe`, `hVz` of the
cell, over the realized alphabet of the two vacuum lifts of the cell under the anchor rule `vacLaw` of Lemma 15.16:

* `cellLastClosure`: the vacuum of each probe is a closed projection of the word chain of the probe, with the scale
  `1 / s`; `cellLastιC`: the inclusion of the letter of each vacuum lift into its probe, an actual isometry with range
  projection the vacuum, reading the state of the letter as the unit of the probe and back, natural for the passages of
  the lift and of the probe through `W` and `Wᵛ`; `cellLastVacuum`: these data as a vacuum on the letter of each lift
  (`Detectors.Alpha.LiftVacuum`), whose algebra is the vacuum algebra `D_0` or `A_0` of Lemma 15.17;
* `cellLastCross`: the joint crossing `C` at the cell; it twists the two probes and passes both vacua
  (`cellLastCross_twist`, `cellLastCross_vacL`, `cellLastCross_vacR`, Lemma 15.16), is the identity through
  `W` and `Wᵛ` (`cellLastCross_letterNatural`) and is natural for the strand of each lift (`cellLastCross_natural`,
  the proof of Lemma 15.16 with the anchor rule at the position of the cell);
* `cellLastBraided`: **the two vacua at the cell as braided strands**, twisted by `C` compressed to the letters of the
  lifts; its host is the twisted vacuum `C_0 = A_0 ⊗_τ D_0` of the whole lift at the cell, with its self-passage
  (Section 15).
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
open scoped RNatCell.Notation.VacE

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LState" => Detectors.Alpha.lstate (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
  conj keep roots l₀ hl₀ r₀ hr₀ hw) (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw).side) (side := id)
  (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

without_info_trees
open scoped RNatCell.Notation.AW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chain" => Detectors.Alpha.wordChain (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
  positive
  conj keep roots l₀ hl₀ r₀ hr₀ hw) (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw).side) (side := id)
  (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped Notation.Strand_2

without_info_trees
open scoped RNatCell.Notation.XC_2

without_info_trees
open scoped Notation.CrossE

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

/-! ### The vacuum on the letter of each lift -/

/-- A map of the words over the alphabet of the cell whose Gram vanishes is zero. -/
theorem cellLast_faithful {U W : Detectors.Alpha.AWords (LObj)} (f : U ⟶ W) (h : f ≫ (AW).adjoint f = 0) :
    f = 0 := by
  have h' : f.hom.hom ≫ BimCat.adj f.hom.hom = 0 := congrArg (fun g => g.hom.hom) h
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  exact BimCat.eq_zero_of_comp_adj _ h'

/-- **The vacuum of each probe at the cell is closed** (Lemma 15.17) in the words over the alphabet, with
the scale `1 / s`, from its unit, exposed and vacuum rows. -/
theorem cellLastClosure (x : Bool) :
    RangeClosure ((Chain) x)
      (InducedCategory.homMk ((VacE) x) : ((Chain) x).obj ⟶ ((Chain) x).obj)
      (((cellVacScale M d x : ℕ) : ℝ)⁻¹) := by
  have hs : ((((cellVacScale M d x : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = ((cellVacScale M d x : ℂ))⁻¹ := by
    push_cast; rfl
  exact Detectors.Alpha.wordChain_rangeClosure
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id) (Lifts) x hs
    (cellVacE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    (cellVacE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    (cellVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    (cellVacE_exposed M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    (cellVacE_vacuum M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)
    (inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos M d x)))
    (fun f h => cellLast_faithful M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw f h)

/-- **The inclusion of the letter of a vacuum lift into its probe** at the cell: the inclusion into the first power of
the probe, followed by the unitor. -/
noncomputable def cellLastιC (x : Bool) : ((Lifts) x).range ⟶ ((ExtC).side x).probe.obj :=
  ((Lifts) x).incl ≫ (ρ_ (((ExtC).side x).probe.obj)).hom

/-- The inclusion of the letter of a vacuum lift into its probe is an isometry. -/
theorem cellLastι_iso (x : Bool) : (IncC) x ≫ (EDagC).adjoint ((IncC) x) = 𝟙 _ :=
  Detectors.Alpha.isometry_rightUnitor ((Lifts) x).incl ((Lifts) x).incl_iso

/-- The range projection of the inclusion of the letter of a vacuum lift is the vacuum of its probe. -/
theorem cellLastι_proj (x : Bool) : (EDagC).adjoint ((IncC) x) ≫ (IncC) x = (VacE) x :=
  Detectors.Alpha.isometry_rightUnitor_proj ((Lifts) x).incl
    (cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x)

/-- **The state of the letter of a vacuum lift, read in its probe, is the unit of the probe** (Section 15). -/
theorem cellLastState_ι (x : Bool) :
    (LState) (Sum.inr (Sum.inr x)) ≫ (IncC) x = ((ExtC).side x).probe.unit :=
  Detectors.Alpha.state_isometry_unit ((ExtC).side x) ((Lifts) x).incl ((Fix) x)

/-- **The unit of a probe, read in the letter of its vacuum lift, is the state of the letter.** -/
theorem cellLastUnit_ι (x : Bool) :
    ((ExtC).side x).probe.unit ≫ (EDagC).adjoint ((IncC) x) = (LState) (Sum.inr (Sum.inr x)) :=
  Detectors.Alpha.unit_isometry_state ((ExtC).side x) ((Lifts) x).incl

/-- The inclusion of the letter of a vacuum lift into its probe is actual. -/
theorem cellLastι_actual (x : Bool) : (IncC) x ∈ (EActC).actual :=
  (EActC).comp_mem ((Lifts) x).incl_actual ((EActC).rightUnitor_mem _)

/-- **The inclusion of the letter of a vacuum lift into its probe is natural for their passages through the
letters** (Lemma 15.16 preamble). -/
theorem cellLastι_letterNatural (x b : Bool) :
    ObjNatural (((Lifts) x).letterPassage b) (((ExtC).side x).letterPassage b) ((IncC) x) :=
  (objNatural_restrict (((ExtC).side x).powerPassage b ((Lifts) x).n) ((Lifts) x).incl ((Lifts) x).incl_iso
    (((Lifts) x).passes b)).comp (ObjNatural.rightUnitor (((ExtC).side x).letterPassage b))

/-- **The vacuum on the letter of each lift at the cell** (Lemma 15.17): the closed vacuum of the probe split by the
inclusion of the letter. -/
noncomputable def cellLastVacuum (x : Bool) :
    Detectors.Alpha.LiftVacuum
      (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
      (side := id) (Lifts) x where
  E := (VacE) x
  s := ((cellVacScale M d x : ℕ) : ℝ)⁻¹
  closure := cellLastClosure M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw x
  ι := (IncC) x
  iso := cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x
  proj := cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x
  state := cellLastState_ι M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x
  unit := cellLastUnit_ι M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw x
  actual := cellLastι_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    x
  natural := cellLastι_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw x

without_info_trees
variable (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
  ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    x).wordPassage))

/-! ### The joint crossing at the cell -/

without_info_trees
variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **The joint crossing at the cell of the last pair of slots** (Lemma 15.16): the crossing of the left probe at `r₀`
through the mirror probe at `l₀`, with corner the crossing of the corners. -/
noncomputable def cellLastCross : (ExtC).P.obj ⊗ (ExtC).Q.obj ⟶ (ExtC).Q.obj ⊗ (ExtC).P.obj :=
  (XC).jointCrossing.C

/-- **The joint crossing twists the two probes of the cell** (Lemmas 15.16 and 15.17). -/
theorem cellLastCross_twist : SymPlGH.Evaluation.Odd.Fine.TwistPassage (ExtC).Q (ExtC).P (CrossE) :=
  (XC).jointCrossing_twistPassage (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)

/-- **The joint crossing passes the vacuum of the left probe** on its passing strand (Section 15). -/
theorem cellLastCross_vacL :
    ((VacE) false ▷ (ExtC).Q.obj) ≫ (CrossE) = (CrossE) ≫ ((ExtC).Q.obj ◁ (VacE) false) :=
  JointCrossing.natural_slotP (XC).jointCrossing (XC) (XC).crossing_corner
    (cellVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
    (Detectors.Alpha.comp_padded _ _
      (cellIncA_vac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (l₀, r₀) hVe hpe hVz))
    (M.shoreCutTwist_vacLeft d O hV hp pDL pDR (M.outerFamily.slotAt O.sort true r₀)
      (M.outerFamily.slotAt O.sort false l₀) pAR pL1 pLv pAL pR1 pRv (M.outerFamily.sort_slotAt true r₀)
      (M.outerFamily.sort_slotAt false l₀) (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
      (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
      (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz) (M.leftVacuum d) rfl)

/-- **The joint crossing passes the vacuum of the mirror probe** on its passed strand (Section 15). -/
theorem cellLastCross_vacR :
    ((ExtC).P.obj ◁ (VacE) true) ≫ (CrossE) = (CrossE) ≫ ((VacE) true ▷ (ExtC).P.obj) :=
  JointCrossing.natural_slotQ (XC).jointCrossing (XC) (XC).crossing_corner
    (cellVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
    (Detectors.Alpha.comp_padded _ _
      (cellIncB_vac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d (l₀, r₀) hVe hpe hVz))
    (M.shoreCutTwist_vacRight d O hV hp pDL pDR (M.outerFamily.slotAt O.sort true r₀)
      (M.outerFamily.slotAt O.sort false l₀) pAR pL1 pLv pAL pR1 pRv (M.outerFamily.sort_slotAt true r₀)
      (M.outerFamily.sort_slotAt false l₀) (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
      (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
      (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz) (M.rightVacuum d) rfl)

/-- **The joint crossing is the identity through `W` and `Wᵛ`** (for Lemma 15.17) for the passages
of the two probes of the
cell. -/
theorem cellLastCross_letterNatural (b : Bool) :
    ObjNatural ((((ExtC).side false).letterPassage b).tensorLeft (((ExtC).side true).letterPassage b))
      ((((ExtC).side true).letterPassage b).tensorLeft (((ExtC).side false).letterPassage b)) (CrossE) := by
  cases b
  · exact (XC).crossing_natural_W
  · exact (XC).crossing_natural_Wd

/-- The position of the cell acts equally on both sides of the probe of each side. -/
theorem cellPosE_side : ∀ p : Bool,
    UnitCommutes (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      ((ExtC).side p).probe.obj
  | false => cellPosE_P M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  | true => cellPosE_Q M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- The position of the cell acts equally on both sides of the letter of each vacuum lift. -/
theorem cellPosE_lift (p : Bool) : UnitCommutes (XC).e ((Lifts) p).range :=
  Detectors.Alpha.unitCommutes_of_isometry _
    (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw p)
    (cellPosE_side M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw p)

/-- The joint crossing carries the product of the units of the two probes to the reversed product. -/
theorem cellLastCross_unit :
    ((λ_ (𝟙_ _)).inv ≫ (((ExtC).side false).probe.unit ⊗ₘ ((ExtC).side true).probe.unit)) ≫ (CrossE) =
      (λ_ (𝟙_ _)).inv ≫ (((ExtC).side true).probe.unit ⊗ₘ ((ExtC).side false).probe.unit) :=
  Detectors.Alpha.twist_unit_tensor
    (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe
      hVz)

/-- **The joint crossing is natural for the strand of each vacuum lift** (Lemma 15.16, with the anchor rule of
Lemma 15.16 at the position of the cell). -/
theorem cellLastCross_natural (p : Bool) :
    ((Strand) p).Natural (InducedCategory.homMk (CrossE) : ((Chain) false).obj ⊗ ((Chain) true).obj ⟶
      ((Chain) true).obj ⊗ ((Chain) false).obj) :=
  Detectors.Alpha.liftStrand_natural_cutCross (D := ExtC) (S := (ExtC).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
    (Hut) vacLaw p (l := false) (r := true) (XC).e_idem (XC).gram_inverse
    (cellPosE_lift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz
      p)
    (CrossE)
    (cellLastCross_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
    (ChainData.JointCorner.crossing_right_actual (XC))

/-! ### The braided strands of the two vacua at the cell -/

/-- **The two vacua at the cell of the last pair of slots as braided strands** (Lemmas 15.16 and 15.17): the vacuum
algebras `A_0` (the mirror probe at `l₀`, `true`) and `D_0` (the left probe at `r₀`, `false`)
on the letters of their lifts, twisted by the joint crossing compressed to the letters, with the passages of the
lifts. -/
noncomputable def cellLastBraided :
    Chains.BraidedStrands (fun x => ((Vac) x).alg)
      (Detectors.Alpha.liftVacTau (D := ExtC) (S := (ExtC).side) (side := id) (Lifts) (Vac) (CrossE)) :=
  Detectors.Alpha.liftVacuaBraided (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix) (Hut) vacLaw
    (Vac) (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw hVe
      hpe hVz)
    (cellLastCross_vacL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe
      hVz)
    (cellLastCross_vacR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe
      hVz)
    (cellLastCross_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      vacLaw hVe hpe hVz)
    (cellLastCross_letterNatural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw
      hVe hpe hVz)

end SymPlGH.Evaluation.Odd.Record
