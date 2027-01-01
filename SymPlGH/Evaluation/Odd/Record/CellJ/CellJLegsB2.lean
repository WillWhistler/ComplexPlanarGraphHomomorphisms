module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSquare
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMidOneB2
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the legs of a chart and at their action in the middle (Lemma 15.17)

Section 15 (feed the units and the seed, all transparent; the cup of the wires is passed
literally by the genuine mates), Lemma 15.17 (act on W^v e and eW in the middle by the C-actions),
Lemma 15.17 (the action is natural for the code passages by the action
squares).

At the cell of a support pair, a map of words carries its slot conjugates (`ConjNatE` of its realization) when it is
built from maps that do:

* `conjNatE_homComp`, `conjNatE_realize_tensor`, `conjNatE_homWhiskerLeft`,
  `conjNatE_homWhiskerRight`: composites, products and whiskerings;
* `conjNatE_realize_leftUnitor_hom`, `conjNatE_realize_rightUnitor_wire`: the unitors (the right unitor at a letter of
  the wire);
* `cutState_cellCup`, `conjNatE_cellCapWvW`: the cup of `Wᵛ W` factors (the lifts pass it literally by the genuine
  mates), so its adjoint, the evaluation of `Wᵛ W`, carries its slot conjugates;
* `conjNatE_cellPosL`, `conjNatE_cellPosR`: the cuts by the position of the cell (actual idempotents);
* `conjNatE_cellLegL`, `conjNatE_cellLegR`, `conjNatE_cellMidTheta`: **the legs of a chart carrying its slot
  conjugates, and their action in the middle, carry their slot conjugates**;
* `cellMidTheta_cutSquare`, `cellLegs_cutSquare`: the square of the realized action in the middle with the cut
  crossing of a code whose cut crossing has its bridge;
* `cellPinAct_newSquare_legs`: **the action with the pin moved, from the legs of a chart, is natural for the passages
  of a new code** with a bridge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of the left unitor is the adjoint of the realization of its inverse.** -/
theorem realize_leftUnitor_hom_adjoint (U : FreeMonoidalCategory L) :
    A.realize (U := FreeMonoidalCategory.unit.tensor U) (V := U) (λ_ (aread A.obj U)).hom =
      d.adjoint (A.realize (U := U) (V := FreeMonoidalCategory.unit.tensor U) (λ_ (aread A.obj U)).inv) := by
  show _ = d.adjoint (d.adjoint (A.rincl U) ≫ (λ_ (aread A.obj U)).inv ≫
    A.rincl (FreeMonoidalCategory.unit.tensor U))
  rw [adjoint_comp', adjoint_comp', adjoint_adjoint', adjoint_leftUnitor_inv, Category.assoc]
  rfl

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY Notation.ExtCY_2 Notation.EDagY
  Notation.crLetterY

variable {Y}

/-! ### Composites, products, whiskerings and unitors -/

/-- **The composite of two maps of words carrying their slot conjugates carries them.** -/
theorem conjNatE_homComp {U V W : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ V) (g : V ⟶ W)
    (hf : ConjNatE (Y := Y) ((AlphY).realize f.hom)) (hg : ConjNatE (Y := Y) ((AlphY).realize g.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (f ≫ g).hom) :=
  ConjNatE.of_eq (Detectors.Alpha.Realized.realize_comp (AlphY) (U := U) (V := V) (W := W) f.hom g.hom)
    (hf.comp hg)

/-- **The product of two maps of words carrying their slot conjugates carries them.** -/
theorem conjNatE_realize_tensor {U U' V V' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U') (g : V ⟶ V')
    (hf : ConjNatE (Y := Y) ((AlphY).realize f.hom)) (hg : ConjNatE (Y := Y) ((AlphY).realize g.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (f ⊗ₘ g).hom) :=
  ConjNatE.of_eq (Detectors.Alpha.Realized.realize_tensor (AlphY) (U := U) (U' := U') (V := V) (V' := V') f.hom g.hom)
    (hf.tensorW hg)

/-- **A map of words carrying its slot conjugates carries them beside a word on the right.** -/
theorem conjNatE_homWhiskerRight {U V : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ V)
    (Z : Detectors.Alpha.AWords (LObjY)) (hf : ConjNatE (Y := Y) ((AlphY).realize f.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (f ▷ Z).hom) := by
  have h := conjNatE_realize_tensor f (𝟙 Z) hf (conjNatE_rproj Z)
  rwa [MonoidalCategory.tensorHom_id] at h

/-- **A map of words carrying its slot conjugates carries them beside a word on the left.** -/
theorem conjNatE_homWhiskerLeft (Z : Detectors.Alpha.AWords (LObjY)) {U V : Detectors.Alpha.AWords (LObjY)}
    (f : U ⟶ V) (hf : ConjNatE (Y := Y) ((AlphY).realize f.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (Z ◁ f).hom) := by
  have h := conjNatE_realize_tensor (𝟙 Z) f (conjNatE_rproj Z) hf
  rwa [MonoidalCategory.id_tensorHom] at h

/-- **The realized associator of words carries its slot conjugates.** -/
theorem conjNatE_realize_assoc_hom (U V W : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (α_ U V W).hom.hom) :=
  conjNatE_realize_associator_hom U V W

/-- **The realized inverse associator of words carries its slot conjugates.** -/
theorem conjNatE_realize_assoc_inv (U V W : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (α_ U V W).inv.hom) :=
  conjNatE_realize_associator_inv U V W

/-- **The realized left unitor of a word carries its slot conjugates**: it is the adjoint of the range projection. -/
theorem conjNatE_realize_leftUnitor_hom (U : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (λ_ U).hom.hom) := by
  have hinv : ConjNatE (Y := Y) ((AlphY).realize (U := U) (V := FreeMonoidalCategory.unit.tensor U)
      (λ_ (Detectors.Alpha.aread (LObjY) U)).inv) :=
    ConjNatE.of_eq ((Detectors.Alpha.Realized.realize_leftUnitor_inv (AlphY) U).trans
      (Detectors.Alpha.Realized.realize_id (AlphY) U).symm) (conjNatE_rproj U)
  have e := Detectors.Alpha.Realized.realize_leftUnitor_hom_adjoint (AlphY) U
  exact ConjNatE.of_eq e hinv.adjoint

/-- The comparison of the word of a letter beside the empty word with the word of the letter is the identity. -/
theorem appendIso_nil_rightUnitor (b : Bool) :
    ((ExtCY).appendIso [b] []).hom ≫ (ρ_ ((ExtCY).wordObj [b])).hom = 𝟙 _ := by
  change (((ExtCY).letter b ◁ (λ_ (𝟙_ _)).inv) ≫ (α_ _ _ _).inv) ≫ (ρ_ ((ExtCY).letter b ⊗ 𝟙_ _)).hom = 𝟙 _
  monoidal

/-- **The realized right unitor at a letter of the wire carries its slot conjugates.** -/
theorem conjNatE_realize_rightUnitor_wire (b : Bool) :
    ConjNatE (Y := Y) ((AlphY).realize
      (ρ_ (show Detectors.Alpha.AWords (LObjY) from FreeMonoidalCategory.of (Sum.inl b))).hom.hom) := by
  have e := Detectors.Alpha.Realized.realize_rightUnitor_hom (AlphY)
    (FreeMonoidalCategory.of (Sum.inl b) : Detectors.Alpha.AWords (LObjY))
  refine ConjNatE.of_eq e ?_
  rw [← Category.assoc]
  refine ConjNatE.comp (ConjNatE.of_eq (appendIso_nil_rightUnitor b) (conjNatE_id [b])) ?_
  exact ConjNatE.of_eq (Detectors.Alpha.Realized.realize_id (AlphY) _).symm (conjNatE_rproj _)

/-! ### The cup and the evaluation of `Wᵛ W` -/

variable (Y) in
/-- **The cup of the wires as a state of `Wᵛ W`.** -/
abbrev cellCupWvW : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ cellWv Y ⊗ cellW Y :=
  InducedCategory.homMk (ExtCY).cup

/-- The cup of the wires read through the realization of `Wᵛ W` is the cup of the word `Wᵛ W`. -/
theorem cellCup_rincl : (ExtCY).cup ≫ (AlphY).rincl (cellWv Y ⊗ cellW Y) = Detectors.Alpha.wireCupWord (ExtCY) := by
  change (ExtCY).cup ≫ (((ρ_ ((ExtCY).letter true)).inv ⊗ₘ (ρ_ ((ExtCY).letter false)).inv) ≫
    ((ExtCY).appendIso [true] [false]).inv) = (ExtCY).cup ≫ (ExtCY).Wd ◁ (ρ_ (ExtCY).W).inv
  congr 1
  change ((ρ_ ((ExtCY).letter true)).inv ⊗ₘ (ρ_ ((ExtCY).letter false)).inv) ≫
    (α_ _ _ _).hom ≫ ((ExtCY).letter true ◁ (λ_ ((ExtCY).letter false ⊗ 𝟙_ _)).hom) =
      (ExtCY).letter true ◁ (ρ_ ((ExtCY).letter false)).inv
  monoidal

/-- **The cup of `Wᵛ W` factors** (Section 15): it has a fixed transport and the lifts pass it literally by the
genuine mates, with the identity as idempotent. -/
theorem cutState_cellCup : CutState (Y := Y) (cellCupWvW Y) := by
  have hr : (AlphY).realize (cellCupWvW Y).hom =
      ((ExtCY).cup ≫ (AlphY).rincl (cellWv Y ⊗ cellW Y)) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (congrArg (· ≫ _) ((EDagY).adjoint_id _)).trans (Category.id_comp _)
  refine ⟨_, _, hr, ?_, fun y => ?_, (EActY).id_mem _, Category.id_comp _⟩
  · change TFix Y ((cellTransportE Y) ((ExtCY).cup ≫ (((ρ_ ((ExtCY).letter true)).inv ⊗ₘ
      (ρ_ ((ExtCY).letter false)).inv) ≫ ((ExtCY).appendIso [true] [false]).inv)))
    exact tfix_comp tfix_cup (tfix_comp (tfix_tensorHom (tfix_rightUnitor_inv ((crLetterY) true))
      (tfix_rightUnitor_inv ((crLetterY) false))) (tfix_appendIso_inv [true] [false]))
  · exact (congrArg (fun φ => ((Y.codeLifts y).wordPassage ((AlphY).rword (cellWv Y ⊗ cellW Y))).Transparent φ)
      cellCup_rincl).mpr (Detectors.Alpha.lift_cup_transparent (Y.codeLifts y))

/-- **The evaluation of `Wᵛ W` carries its slot conjugates**: the adjoint of the cup, which factors. -/
theorem conjNatE_cellCapWvW : ConjNatE (Y := Y) ((AlphY).realize (cellCapWvW Y).hom) := by
  have h := (CutState.conj_nat_e (cutState_cellCup (Y := Y))).adjoint
  exact ConjNatE.of_eq (Detectors.Alpha.Realized.realize_adjoint (AlphY) (cellCupWvW Y).hom).symm h

/-! ### The cuts by the position of the cell -/

/-- **An actual idempotent of a word carries its slot conjugates** (the projection rule, Lemma 15.16). -/
theorem conjNatE_realize_idem {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} (he : e.hom ∈ (EActY).actual)
    (hidem : e.hom ≫ e.hom = e.hom) : ConjNatE (Y := Y) ((AlphY).realize e.hom) :=
  ConjNatE.of_wire (conjNat_wireOf_idem (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) he)
    ((Detectors.Alpha.Realized.realize_comp (AlphY) _ _).symm.trans (congrArg (AlphY).realize hidem)))

/-- **The cut of `W` by the position of the cell carries its slot conjugates.** -/
theorem conjNatE_cellPosL : ConjNatE (Y := Y) ((AlphY).realize (cellPosL Y).hom) :=
  conjNatE_realize_idem (cellPosL_actual Y) ((lact_comp (PosEY) (PosEY) _).trans (congrArg (fun o => lact o _)
    (cellPosE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)))

/-- **The cut of `Wᵛ` by the position of the cell carries its slot conjugates.** -/
theorem conjNatE_cellPosR : ConjNatE (Y := Y) ((AlphY).realize (cellPosR Y).hom) :=
  conjNatE_realize_idem (cellPosR_actual Y) ((ract_comp (PosEY) (PosEY) _).trans (congrArg (fun o => ract o _)
    (cellPosE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)))

/-! ### The legs and their action in the middle -/

/-- **The left leg of a chart carrying its slot conjugates carries them** (Lemma 15.17). -/
theorem conjNatE_cellLegL {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) : ConjNatE (Y := Y) ((AlphY).realize (cellLegL Y χ).hom) := by
  unfold cellLegL
  exact conjNatE_homComp _ _ (conjNatE_homWhiskerRight χ (cellW Y) hχ)
    (conjNatE_homComp _ _ (conjNatE_realize_assoc_hom _ _ _)
      (conjNatE_homComp _ _ (conjNatE_homWhiskerLeft (cellW Y) _ conjNatE_cellCapWvW)
        (conjNatE_homComp _ _ (conjNatE_realize_rightUnitor_wire false) conjNatE_cellPosL)))

/-- **The right leg of a chart carrying its slot conjugates carries them** (Lemma 15.17). -/
theorem conjNatE_cellLegR {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : ConjNatE (Y := Y) ((AlphY).realize χ.hom)) : ConjNatE (Y := Y) ((AlphY).realize (cellLegR Y χ).hom) := by
  unfold cellLegR
  exact conjNatE_homComp _ _ (conjNatE_homWhiskerLeft (cellWv Y) χ hχ)
    (conjNatE_homComp _ _ (conjNatE_realize_assoc_inv _ _ _)
      (conjNatE_homComp _ _ (conjNatE_homWhiskerRight _ (cellWv Y) conjNatE_cellCapWvW)
        (conjNatE_homComp _ _ (conjNatE_realize_leftUnitor_hom _) conjNatE_cellPosR)))

/-- **The action in the middle of two maps carrying their slot conjugates carries them** (Lemma 15.17). -/
theorem conjNatE_cellMidTheta {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : ConjNatE (Y := Y) ((AlphY).realize r.hom))
    (hl : ConjNatE (Y := Y) ((AlphY).realize l.hom)) :
    ConjNatE (Y := Y) ((AlphY).realize (cellMidTheta Y r l).hom) :=
  conjNatE_homComp _ _ (conjNatE_homWhiskerRight _ (cellW Y) (conjNatE_realize_assoc_inv _ _ _))
    (conjNatE_homComp _ _ (conjNatE_homWhiskerRight _ (cellW Y)
      (conjNatE_homWhiskerRight r X₂ hr))
      (conjNatE_homComp _ _ (conjNatE_realize_assoc_hom _ _ _)
        (conjNatE_homWhiskerLeft (cellWv Y) l hl)))

/-! ### The squares with the cut crossings of the codes -/

/-- **The square of the realized action in the middle with the cut crossing of a code** whose cut crossing has its
bridge (Lemma 15.17), from the slot conjugates of the two actions. -/
theorem cellMidTheta_cutSquare {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hrE : ConjNatE (Y := Y) ((AlphY).realize r.hom)) (hlE : ConjNatE (Y := Y) ((AlphY).realize l.hom))
    {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) (hbr : RealizedBridge Y Xs) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire (cellMidTheta Y r l)) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire (cellMidTheta Y r l)) :=
  cutSquare_of_conjNatE Xs (cellMidTheta_actual Y hr hl) (conjNatE_cellMidTheta hrE hlE) hbr

/-- **The square of the realized action in the middle of the legs of a chart with the cut crossing of a code**
whose cut crossing has its bridge, for an actual chart carrying its slot conjugates (Lemma 15.17). -/
theorem cellLegs_cutSquare {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) (hbr : RealizedBridge Y Xs) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire (cellMidTheta Y (cellLegR Y χ) (cellLegL Y χ))) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ (H ⊗ H)) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l)
          (Y.realizeWire (cellMidTheta Y (cellLegR Y χ) (cellLegL Y χ))) :=
  cellMidTheta_cutSquare (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (conjNatE_cellLegR hχE)
    (conjNatE_cellLegL hχE) Xs hbr

end RNatCell

end SymPlGH.Evaluation.Odd.Record
