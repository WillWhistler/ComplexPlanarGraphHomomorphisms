module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterData
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the comparison code on the cut range through its own word (Lemma 15.17)

Lemma 15.17 (the codes of the cell are anchored ranges on the total-zero lifts; the bundle
of a lifted code is braided commutative, checked on the whole lift), Lemma 15.17 (`J` is the
range `(D ⊗ D) J′` in `X_t ⊗ X_f`, braided commutative).

At the cell of a support pair, for the comparison code `jCutCode` on the cut range, with an end-cut map `Dm` that
is natural for the passages of the two host letters through `W` and `Wᵛ` (`JCutWireNat`):

* `jCutLetterPasses`, `jCutLetterData`, `jCutSortCodeOld`: the passages of its word through the wires, its data at
  its opened word, and the code of the cell;
* `jCutLiftProj`, `jCutLiftSelf`, `jCutLiftMul`, `JCutLiftComm`: the cut range carried to the lift word, the crossing
  of the lift word through itself compressed from the realization word, the carried product, and the statement that
  the crossing fixes the carried product on the cut range;
* `jCutSortCode_selfPassMul_of`, `jCutSelfPassAll_of`: **the passage of the code through its own word fixes its
  product on the range** when the crossing of the lift word fixes the carried product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.FullCY Notation.EDagY Notation.InclY
  Notation.InclIso Notation.InclAct Notation.RY Notation.CoY Notation.JCRY Notation.PLL_2

variable (Dm : (CoY) ⟶ (CoY))

/-- **The end cut is natural for the passages of the two host letters through the wires.** -/
def JCutWireNat : Prop :=
  ∀ b, ObjNatural (Y.jLetterPass b) (Y.jLetterPass b) (Dm ⊗ₘ Dm)

/-! ### The passages of the word of the code through the wires -/

set_option maxHeartbeats 1000000 in
/-- **The cut range is natural for the passages of the word of the code through the wires.** -/
theorem jCutRange_objNatural (hE : Y.JCutWireNat Dm) (b : Bool) :
    ObjNatural (Y.jLetterPass b) (Y.jLetterPass b) (JCRY Dm) := by
  have hI := cellJIncl_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos b
  have hR := cJRange_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos b
  have a := hI.adjoint.comp ((hI.comp (((hE b).comp hR).comp hI.adjoint)).comp hI)
  exact a

variable (n : ℕ) (h : Y.JCutCodeLaws Dm n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The passage of the word of the code passes its product before scaling.** -/
theorem jCutLetterPass_natMul (hE : Y.JCutWireNat Dm) (c : Bool) :
    ObjNatural ((Y.jLetterPass c).tensorLeft (Y.jLetterPass c)) (Y.jLetterPass c) (Y.jCutMul₀ Dm n h).hom := by
  rw [Y.jCutMul₀_hom Dm n h]
  have hR := Y.jCutRange_objNatural Dm hE c
  have hM := cJMulRaw_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
  exact (ObjNatural.tensor hR hR).comp (hM.comp hR)

set_option maxRecDepth 8000 in
/-- **The passage of the word of the code flips its unit before scaling.** -/
theorem jCutLetterPass_unitFlip (c : Bool) :
    ObjNatural (Passage.ofUnit ((ExtCY).letter c)) (Y.jLetterPass c) (Y.jCutUnit₀ Dm n h).hom := by
  rw [Y.jCutUnit₀_hom Dm n h]
  have hu := cellJHostUnit_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c
  exact (ObjNatural.leftUnitor_inv (Passage.ofUnit ((ExtCY).letter c))).comp (ObjNatural.tensor hu hu)

set_option maxHeartbeats 400000 in
/-- The cut range of the code is natural for the passages of its word through the wires. -/
theorem jCutLetterPass_natE (hE : Y.JCutWireNat Dm) (b : Bool) :
    ((Y.jCutCode Dm n h).e.hom ▷ (ExtCY).letter b) ≫ (Y.jLetterPass b).map =
      (Y.jLetterPass b).map ≫ ((ExtCY).letter b ◁ (Y.jCutCode Dm n h).e.hom) :=
  Y.jCutRange_objNatural Dm hE b

/-- **The passages of the word of the code on the cut range through `W` and `Wᵛ`** (Lemma 15.17). -/
def jCutLetterPasses (hE : Y.JCutWireNat Dm) :
    LetterPasses (AlphY) Y.jWord (Y.jCutCode Dm n h).e.hom (Y.jCutCode Dm n h).e.hom (Y.jCutMul₀ Dm n h).hom
      (Y.jCutUnit₀ Dm n h).hom where
  pass := Y.jLetterPass
  pass_actual := Y.jLetterPass_actual
  natE := Y.jCutLetterPass_natE Dm n h hE
  natPi := Y.jCutLetterPass_natE Dm n h hE
  natMul := Y.jCutLetterPass_natMul Dm n h hE
  natUnit c := (Y.jCutLetterPass_unitFlip Dm n h c).trans (Category.assoc _ _ _)
  mate := Y.jLetterPass_mate

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

/-- **The data of the code on the cut range at its opened word** (Lemma 15.17). -/
theorem jCutLetterData : CellLetterData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) :=
  CellWordCode.letterData_copied Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) Y.jWord_posComm

/-- **The comparison code on the cut range as a code of the cell**, with its data at its opened word. -/
def jCutSortCodeOld : CellSortCode Y :=
  Y.jCutSortCode Dm n h hs (Y.jCutLetterPasses Dm n h hE) (Y.jCutLetterData Dm n h hs hE)

/-! ### The cut range on the lift word -/

/-- The cut range is fixed by the projection onto the lift word on the right. -/
theorem jCutRange_pdd : (JCRY Dm) ≫ (EDagY).adjoint (InclY) ≫ (InclY) = (JCRY Dm) :=
  cJCutRange_incl_rightOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

/-- The cut range is fixed by the projection onto the lift word on the left. -/
theorem jCutRange_pdd' : (EDagY).adjoint (InclY) ≫ (InclY) ≫ (JCRY Dm) = (JCRY Dm) :=
  cJCutRange_incl_leftOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm

/-- **The cut range carried to the lift word**, `j J jᴴ`. -/
def jCutLiftProj : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range :=
  (InclY) ≫ (JCRY Dm) ≫ (EDagY).adjoint (InclY)

/-- The inclusion of the lift word into the word of the code on the cut range. -/
def jCutLiftInclW : (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range ⟶
    Detectors.Alpha.aread (AlphY).obj (Y.jCutSortCodeOld Dm n h hs hE).U :=
  InclY

/-! ### The lift word in the word of the realization list of the comparison code -/

/-- **The inclusion of the lift word into the word of the realization list of the comparison code**, `ι_w = j ι`. -/
abbrev jCutLiftAnchor := Y.jCutLiftInclW Dm n h hs hE ≫ (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom

/-- The inclusion of the lift word into the word of the realization list is an isometry. -/
theorem jCutLiftAnchor_iso : Y.jCutLiftAnchor Dm n h hs hE ≫ (EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) = 𝟙 _ :=
  comp_iso_of (InclIso) (Y.sortIota_iso _)

/-- The inclusion of the lift word into the word of the realization list is actual. -/
theorem jCutLiftAnchor_actual : Y.jCutLiftAnchor Dm n h hs hE ∈ (EActY).actual :=
  (EActY).comp_mem (InclAct) (Y.sortIota_actual _)

/-- **The passage of the comparison code through a letter, cut by `ι_wᴴ ι_w`, is the passage of the lift word carried
along `ι_w`.** -/
theorem jCutSortPass_liftCut (b : Bool) :
    (((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftAnchor Dm n h hs hE) ▷ (ExtCY).letter b) ≫
        (Y.sortPass (Y.jCutSortCodeOld Dm n h hs hE) b).hom.hom =
      ((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ▷ (ExtCY).letter b) ≫ (Y.gradeLiftPass b).map ≫
        ((ExtCY).letter b ◁ Y.jCutLiftAnchor Dm n h hs hE) := by
  have hn : (Y.jCutLiftInclW Dm n h hs hE ▷ (ExtCY).letter b) ≫ ((Y.jCutSortCodeOld Dm n h hs hE).Pw.pass b).map =
      (Y.gradeLiftPass b).map ≫ ((ExtCY).letter b ◁ Y.jCutLiftInclW Dm n h hs hE) := Y.jLiftIncl_objNatural b
  exact letter_liftCut (Y.sortIota_iso _) hn (Y.sortPass_hom_hom _ b)

set_option maxHeartbeats 1720000 in
/-- **The cable of the comparison code through a tree of letters, cut by `ι_wᴴ ι_w`, is the cable of the lift word
carried along `ι_w`.** -/
theorem jCutCab_liftCut : ∀ x : WireTree,
    (((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftAnchor Dm n h hs hE) ▷ Y.selfTreeObj x) ≫
        ((RY).cab (Y.sortPass (Y.jCutSortCodeOld Dm n h hs hE)) x).hom.hom =
      ((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ▷ Y.selfTreeObj x) ≫ Y.gradeLiftTreeCab x ≫
        (Y.selfTreeObj x ◁ Y.jCutLiftAnchor Dm n h hs hE)
  | .unit => conjCab_nil
  | .letter b => Y.jCutSortPass_liftCut Dm n h hs hE b
  | .tensor x y => cutCab_tensor (Y.jCutLiftAnchor_iso Dm n h hs hE) (jCutCab_liftCut x) (jCutCab_liftCut y)

set_option maxHeartbeats 6080000 in
/-- **The range projection of the inclusion of the lift word passes the cable of the lift word through the word of
the realization list of the comparison code** (the projection rule over the whole bank). -/
theorem jCutLift_rule :
    (_ ◁ ((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftAnchor Dm n h hs hE)) ≫
        Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) =
      Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) ≫
        (((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftAnchor Dm n h hs hE) ▷ _) := by
  have hι := Y.jCutLiftAnchor_actual Dm n h hs hE
  let ψ : (RY).evalTree (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) ⟶
      (RY).evalTree (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) :=
    ObjectProperty.homMk (InducedCategory.homMk
      ((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftAnchor Dm n h hs hE))
  have hact : ψ.hom.hom ∈ (EActY).actual := (EActY).comp_mem ((EActY).adjoint_mem hι) hι
  have hA : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual :=
    rangeLetterAct_mono (fun hf => Fine.pairOpenedAct_le _ hf) _ _
      (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hact)
  have hidem : ψ.hom.hom ≫ ψ.hom.hom = ψ.hom.hom := by
    simp only [ψ, ObjectProperty.homMk_hom, InducedCategory.homMk_hom, Category.assoc]
    rw [reassoc_of% Y.jCutLiftAnchor_iso Dm n h hs hE]
  have hI : (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) ψ.hom.hom ψ.hom.hom).symm.trans
      (congrArg (AlphY).realize hidem)
  have hc := Y.liftPairCab_natural (.inr true) (.inr false) _ _ ψ
    (fun y _ => Y.codeLifts_projRule_full y _ _ hA hI)
  rw [Y.gradeLiftTreeCab_eq]
  exact hc

/-! ### The crossing and the product on the lift word -/

/-- **The crossing of the lift word through itself**, compressed from its passage through the realization word of the
comparison code. -/
def jCutLiftSelf :
    ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⟶
      ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) :=
  (_ ◁ Y.jCutLiftAnchor Dm n h hs hE) ≫
    Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) ≫
    ((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ▷ _)

/-- **The unscaled product of the comparison code carried to the lift word**, `(j ⊗ j) μ₀ jᴴ`. -/
def jCutLiftMul :
    ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⊗
        ((Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range) ⟶
      (Y.codeLifts (.inr true)).range ⊗ (Y.codeLifts (.inr false)).range :=
  (Y.jCutLiftInclW Dm n h hs hE ⊗ₘ Y.jCutLiftInclW Dm n h hs hE) ≫ (Y.jCutMul₀ Dm n h).hom ≫
    (EDagY).adjoint (Y.jCutLiftInclW Dm n h hs hE)

/-- **The crossing of the lift word through itself fixes the carried product of the comparison code on the range
`e_w = j J′ jᴴ`** (Lemma 15.17: `J` is braided commutative). -/
def JCutLiftComm : Prop :=
  (Y.jCutLiftProj Dm ⊗ₘ Y.jCutLiftProj Dm) ≫ Y.jCutLiftSelf Dm n h hs hE ≫ Y.jCutLiftMul Dm n h hs hE =
    (Y.jCutLiftProj Dm ⊗ₘ Y.jCutLiftProj Dm) ≫ Y.jCutLiftMul Dm n h hs hE

include hs in
/-- The unscaled product of the comparison code is cut by its range on the inputs. -/
theorem jCutMul₀_tensorE :
    ((Y.jCutCode Dm n h).e.hom ⊗ₘ (Y.jCutCode Dm n h).e.hom) ≫ (Y.jCutMul₀ Dm n h).hom = (Y.jCutMul₀ Dm n h).hom :=
  congrArg InducedCategory.Hom.hom (CellWordCode.tensor_mul (Y.jCutWordCode Dm n h hs))

include hs in
/-- The unscaled product of the comparison code lands in its range. -/
theorem jCutMul₀_E : (Y.jCutMul₀ Dm n h).hom ≫ (Y.jCutCode Dm n h).e.hom = (Y.jCutMul₀ Dm n h).hom :=
  congrArg InducedCategory.Hom.hom (CellWordCode.mul_proj (Y.jCutWordCode Dm n h hs))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 380000 in
/-- The projection of the comparison code on the word of its realization list is `ι_wᴴ e_w ι_w`. -/
theorem jCutSortProj_lift :
    (Y.sortProj (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom =
      (EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ≫ Y.jCutLiftProj Dm ≫ Y.jCutLiftAnchor Dm n h hs hE :=
  (Y.sortProj_hom_hom _).trans (proj_lift (E := (Y.jCutCode Dm n h).e.hom) (Y.jCutRange_pdd Dm) (Y.jCutRange_pdd' Dm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 310000 in
/-- The scaled product of the comparison code on the word of its realization list is `a (ι_wᴴ ⊗ ι_wᴴ) μ' ι_w`. -/
theorem jCutSortMul_lift :
    (Y.sortMul (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom =
      (Y.jCutSortCodeOld Dm n h hs hE).K.a • (((EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE) ⊗ₘ
        (EDagY).adjoint (Y.jCutLiftAnchor Dm n h hs hE)) ≫ Y.jCutLiftMul Dm n h hs hE ≫
        Y.jCutLiftAnchor Dm n h hs hE) :=
  (Y.sortMul_hom_hom _).trans (mul_lift (E := (Y.jCutCode Dm n h).e.hom) (Y.jCutRange_pdd Dm) (Y.jCutRange_pdd' Dm)
    (Y.jCutMul₀_tensorE Dm n h hs) (Y.jCutMul₀_E Dm n h hs) _)

/-! ### The passage of the comparison code through its own word -/

/-- **The passage of the comparison code through its own word fixes its product on the range** (for
Lemma 15.17): cut by `ι_wᴴ ι_w`, the cable of the passages of the code through the letters of its realization
list is the cable of the lift word carried along `ι_w`; the range projection of `ι_w` passes that cable, so it is
natural along `ι_w` for the crossing of the lift word through itself, and when this crossing fixes the carried
product on the range of `e_w`, the passage of the code fixes its product on the range. -/
theorem jCutSortCode_selfPassMul_of (hcomm : Y.JCutLiftComm Dm n h hs hE) :
    (Y.jCutSortCodeOld Dm n h hs hE).SelfPassMul := by
  unfold CellSortCode.SelfPassMul
  apply ObjectProperty.hom_ext
  apply InducedCategory.hom_ext
  change ((Y.sortProj (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom ⊗ₘ
        (Y.sortProj (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom) ≫
      ((RY).cab (Y.sortPass (Y.jCutSortCodeOld Dm n h hs hE))
        (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE)))).hom.hom ≫
        (Y.sortMul (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom =
    ((Y.sortProj (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom ⊗ₘ (Y.sortProj (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom) ≫
      (Y.sortMul (Y.jCutSortCodeOld Dm n h hs hE)).hom.hom
  exact cutCross_mul_of (Y.jCutLiftAnchor_iso Dm n h hs hE)
    (natural_of_rule (Y.jCutLiftAnchor_iso Dm n h hs hE) (Y.jCutLift_rule Dm n h hs hE))
    (Y.jCutCab_liftCut Dm n h hs hE _) hcomm _ (Y.jCutSortProj_lift Dm n h hs hE) (Y.jCutSortMul_lift Dm n h hs hE)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
