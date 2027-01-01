module

public import SymPlGH.Paper.Section15CutsTestCutStrand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandPass
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLifts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinStateRead
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldRange

/-!
# Section 15.12, clause (T0) at the cell: the strand of the test carried to the position pair of the cell

Lemma 15.17 (at the pair of the cell the transported lift is the lift), Lemma 15.16 (the strand of a lift passes a
word as the cable of its passages through the letters).

At the pair of the cell the shores of the family at the slots of the cell are the shores of the cell: their probes
pass the letters as the probes of the cell, and the projection of the total-zero lift of the shore of the side is the
total-zero pair `P_DD` of the cell (`famCellProj_homL`, `famCellProj_homR`). So the strand of the test of the side,
carried to the pair of the cell, carries the strand of the test of the cell:

* `carriedAt_testCut`: the total-zero pair is carried;
* `carriedAt_testPower`: the passage of the square of the probe through a letter of the wire is carried;
* `carriedAt_testPass_wireLetter`, `carriedAt_testPass_nil`: the passages of the test through a letter of the wire and
  through the empty word are carried;
* `carriedAt_testPass`: **the passage of the test through every word of the wire is carried to the pair of the
  cell**, by induction on the word with the cables of both strands (`testStrandPass_tensor`, `copyTestPass_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  {a : Pk} (Z : TotalZeroLift (S a)) (lawZ : AnchorLaw Z.wordPassage)

/-- **The cut passage of a word passes a state of a word of the letters `W`, `Wᵛ` up to the cut** (Section 15): when
the total-zero lift passes the realization of the state literally, the passage of the range conjugated by an isometry
`j` carries the state beside the word to the state beside the word cut by `j^* j`. -/
theorem conjPass_realWireState {w₀ : AWords (lobj X)} (j : Z.range ⟶ aread (lobj X) w₀) (w : AWords (lobj X))
    (hw : AllLetters (fun l : Bool ⊕ (Pk ⊕ Ξ) => l.isLeft = true) w)
    (v : 𝟙_ C ⟶ D.wordObj ((liftAlphabet real ru X hru fix).rword w))
    (hv : (Z.wordPassage ((liftAlphabet real ru X hru fix).rword w)).Transparent v) :
    (ρ_ w₀).inv ≫ (w₀ ◁ realWireState real ru X hru fix w v) ≫
        conjPass (liftLettersOf real ru X hru fix hut Z lawZ) j w =
      (λ_ w₀).inv ≫ (realWireState real ru X hru fix w v ▷ w₀) ≫ (w ◁ conjCut d j) := by
  have hn : WordNatural Z.wordPassage
      ((liftAlphabet real ru X hru fix).realize (realWireState real ru X hru fix w v).hom) := by
    rw [realize_realWireState real ru X hru fix w hw v]
    exact wordNatural_of_transparent Z.letterPassage v hv
  have sq := conjPass_natural_of_word (liftLettersOf real ru X hru fix hut Z lawZ) (j := j)
    (realWireState real ru X hru fix w v)
    (liftLettersOf_natural real ru X hru fix hut Z lawZ (realWireState real ru X hru fix w v).hom hn)
  rw [sq, conjPass_unit]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange]

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.UcY Notation.EDagY Notation.EActY Notation.RY
  Notation.PPY Notation.FCTY Notation.FBaseY

set_option hygiene false in
local notation "PLiftY" => cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- The passage of the square of the probe through a letter of the wire, cut by `P_DD`, as a composite of maps of
words. -/
theorem testPassMap_eq_comp (b c : Bool) :
    Y.testPassMap b c = (Y.twoLetterPartHom b ▷ wireLetterWord Y c) ≫
      (InducedCategory.homMk (((ExtCY).side b).powerPassage c 2).map :
        Y.twoLetterWord b ⊗ wireLetterWord Y c ⟶ wireLetterWord Y c ⊗ Y.twoLetterWord b) := rfl

/-- **The carried strand of the test through a letter of the wire is the passage of the carried square of the probe
cut by `P_DD`.** -/
theorem copyTestPass_wireLetter (b c : Bool) :
    Y.copyTestPass b UcY[cellPair₀ Y, wireLetterWord Y c] = (Y.copyTestCut b ▷ UcY[cellPair₀ Y, wireLetterWord Y c]) ≫
      (InducedCategory.homMk (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map :
        Y.copyTestWord b ⊗ UcY[cellPair₀ Y, wireLetterWord Y c] ⟶
          UcY[cellPair₀ Y, wireLetterWord Y c] ⊗ Y.copyTestWord b) := by
  apply InducedCategory.hom_ext
  have hw := Detectors.Alpha.liftLettersOf_wire (D := FExtY) (S := FSidesY) (side := id)
    (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
    (FFixY) (FHutY) (Y.copyTestLift b) (Y.copyTestLift_anchorLaw b) c
  change (_ ▷ (FExtY).letter c) ≫ (Y.copyTestLetters b (Sum.inl c)).map ≫ ((FExtY).letter c ◁ (Y.copyTestLift b).incl) =
    ((Y.copyTestLift b).proj ▷ (FExtY).letter c) ≫
      (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map
  rw [show (Y.copyTestLetters b (Sum.inl c)).map = ((Y.copyTestLift b).letterPassage c).map from hw]
  change (_ ▷ (FExtY).letter c) ≫ (((Y.copyTestLift b).incl ▷ (FExtY).letter c) ≫
      (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map ≫
      ((FExtY).letter c ◁ _)) ≫ ((FExtY).letter c ◁ (Y.copyTestLift b).incl) = _
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight_assoc]
  change ((Y.copyTestLift b).proj ▷ _) ≫ _ ≫ (_ ◁ (Y.copyTestLift b).proj) = _
  have hp : ((Y.copyTestLift b).proj ▷ (FExtY).letter c) ≫
      (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map =
      (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map ≫
        ((FExtY).letter c ◁ (Y.copyTestLift b).proj) := (Y.copyTestLift b).passes c
  have e2 := congrArg (· ≫ ((FExtY).letter c ◁ (Y.copyTestLift b).proj)) hp
  have e3 : ((((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map ≫
      ((FExtY).letter c ◁ (Y.copyTestLift b).proj)) ≫ ((FExtY).letter c ◁ (Y.copyTestLift b).proj) =
      ((Y.copyTestLift b).proj ▷ (FExtY).letter c) ≫
        (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map := by
    have hi : (Y.copyTestLift b).proj ≫ (Y.copyTestLift b).proj = (Y.copyTestLift b).proj :=
      (Y.copyTestLift b).proj_idem
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    erw [hi]
    exact hp.symm
  exact (Category.assoc _ _ _).symm.trans (e2.trans e3)

/-- **The carried strand of the test through a tensor of words is the cable of its passages.** -/
theorem copyTestPass_copyTensor (b : Bool) : CopyPassesTensor Y (Z := Y.copyTestWord b) (Y.copyTestPass b) :=
  fun U U' => Y.copyTestPass_tensor b U U'

/-- **The carried strand of the test through a word `w` is its passage through a word `w'` with the same
realization word and a larger range, compressed by the comparisons** (Section 15). -/
theorem copyTestPass_rangeIn (b : Bool) (w w' : Detectors.Alpha.AWords (FObjY))
    (h : (FAlphY).rword w = (FAlphY).rword w') (hl : (FAlphY).RangeIn w w' h) :
    Y.copyTestPass b w = (Y.copyTestWord b ◁ rwordCmp Y w w' h) ≫ Y.copyTestPass b w' ≫
      (rwordCmp Y w' w h.symm ▷ Y.copyTestWord b) :=
  Detectors.Alpha.conjPass_sandwich _ (rwordCmp Y w w' h) (rwordCmp Y w' w h.symm)
    (Detectors.Alpha.Realized.word_map_of_rangeIn (FAlphY)
      (Detectors.Alpha.liftLettersOf_rule (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
        (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY)
        (Y.copyTestLift b) (Y.copyTestLift_anchorLaw b)) w w' h hl)

/-- **The carried strand of the test passes the cut caps of the pins up to the cut** (Section 15). -/
theorem copyTestPass_pinState (b : Bool) (cs : List PPY) :
    (ρ_ (Y.copyTestWord b)).inv ≫ (Y.copyTestWord b ◁ copyPinState Y cs) ≫ Y.copyTestPass b (copyPinWord Y cs) =
      (λ_ (Y.copyTestWord b)).inv ≫ (copyPinState Y cs ▷ Y.copyTestWord b) ≫
        (copyPinWord Y cs ◁ Y.copyTestCut b) := by
  have hz : ∀ z ∈ copyPinCuts Y cs, UnitCommutes z ((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).probe.obj := by
    unfold copyPinCuts
    exact List.forall_mem_map.2 fun c _ => copyPinCut_commutes Y _ c.1 c.2
  have hv := (Y.copyTestLift b).transparent_cast (copyPinWord_rword Y cs).symm
    (ChainData.pinCaps_lift_transparent
      (ChainData.FamilyLaws.laws (D := FExtY) (S := FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).mate
      (Y.copyTestLift b) (copyPinCuts Y cs) hz)
  exact Detectors.Alpha.conjPass_realWireState (D := FExtY) (S := FSidesY) (side := id)
    (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
    (FFixY) (FHutY) (Y.copyTestLift b) (Y.copyTestLift_anchorLaw b) (Y.copyTestIncl b)
    (copyPinWord Y cs) (copyPinWord_letters Y cs) _ hv

/-- **The carried strand of the test is cut by the test at its output.** -/
theorem copyTestPass_cut (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Y.copyTestPass b U ≫ (U ◁ Y.copyTestCut b) = Y.copyTestPass b U := by
  rw [← MonoidalCategory.id_tensorHom]
  exact Y.copyTestPass_cut_right b U

/-- **The carried strand of the test is cut by the test at its input.** -/
theorem copyTestPass_cutIn (b : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    (Y.copyTestCut b ▷ U) ≫ Y.copyTestPass b U = Y.copyTestPass b U := by
  rw [← MonoidalCategory.tensorHom_id]
  exact Y.copyTestPass_cut_left b U

without_info_trees
set_option maxHeartbeats 1600000 in
/-- The transport to the base words of the total-zero pair of the side `false`, realized at the pair of the cell, is that
of the cell. -/
theorem extHom_testCut_false :
    ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (Y.copyTestCut false).hom) =
      ReadWords.extHom (fun a => ((RngY) a).j) ((AlphY).realize (Y.twoLetterPartHom false).hom) := by
  have h : (Y.copyTestLift false).proj.hom = ((PLiftY) false).proj.hom := by
    kernel_exact famCellProj_homL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (cellPair₀ Y) Y.d
  rw [← Y.conjCut_testIncl false]
  apply InducedCategory.hom_ext
  change _ ≫ (_ ≫ (Y.copyTestLift false).proj.hom ≫ _) ≫ _ = _ ≫ (_ ≫ ((PLiftY) false).proj.hom ≫ _) ≫ _
  rw [h]
  rfl

without_info_trees
set_option maxHeartbeats 1600000 in
/-- The transport to the base words of the total-zero pair of the side `true`, realized at the pair of the cell, is that
of the cell. -/
theorem extHom_testCut_true :
    ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize (Y.copyTestCut true).hom) =
      ReadWords.extHom (fun a => ((RngY) a).j) ((AlphY).realize (Y.twoLetterPartHom true).hom) := by
  have h : (Y.copyTestLift true).proj.hom = ((PLiftY) true).proj.hom := by
    kernel_exact famCellProj_homR Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (cellPair₀ Y) Y.d
  rw [← Y.conjCut_testIncl true]
  apply InducedCategory.hom_ext
  change _ ≫ (_ ≫ (Y.copyTestLift true).proj.hom ≫ _) ≫ _ = _ ≫ (_ ≫ ((PLiftY) true).proj.hom ≫ _) ≫ _
  rw [h]
  rfl

without_info_trees
set_option maxHeartbeats 1600000 in
/-- The total-zero pair of the side `false` of the cell is carried to the pair of the cell. -/
theorem carriedAt_testCut_false : CarriedAt Y (cellPair₀ Y) (Y.twoLetterPartHom false) (Y.copyTestCut false) := by
  have h := Y.extHom_testCut_false
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k

without_info_trees
set_option maxHeartbeats 1600000 in
/-- The total-zero pair of the side `true` of the cell is carried to the pair of the cell. -/
theorem carriedAt_testCut_true : CarriedAt Y (cellPair₀ Y) (Y.twoLetterPartHom true) (Y.copyTestCut true) := by
  have h := Y.extHom_testCut_true
  refine (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self₂ _ _ _).trans ?_)
  have k := congrArg (fun m => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ m.hom)) h
  exact k

/-- **The total-zero pair of the cell is carried to the pair of the cell** by the projection of the lift of the
shore of the side (Lemma 15.17). -/
theorem carriedAt_testCut (b : Bool) : CarriedAt Y (cellPair₀ Y) (Y.twoLetterPartHom b) (Y.copyTestCut b) := by
  cases b
  · exact Y.carriedAt_testCut_false
  · exact Y.carriedAt_testCut_true

set_option maxHeartbeats 4000000 in
/-- **The passage of the square of the probe through a letter of the wire is carried to the pair of the cell.** -/
theorem carriedAt_testPower (b c : Bool) :
    CarriedAt Y (cellPair₀ Y)
      (InducedCategory.homMk (((ExtCY).side b).powerPassage c 2).map :
        Y.twoLetterWord b ⊗ wireLetterWord Y c ⟶ wireLetterWord Y c ⊗ Y.twoLetterWord b)
      (InducedCategory.homMk (((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)).powerPassage c 2).map :
        Y.copyTestWord b ⊗ UcY[cellPair₀ Y, wireLetterWord Y c] ⟶
          UcY[cellPair₀ Y, wireLetterWord Y c] ⊗ Y.copyTestWord b) :=
  (carriedAt_pair₀_iff Y _ _).mpr (by cases b <;> cases c <;> kernel_refl)

set_option maxHeartbeats 4000000 in
/-- The right unitor of the square of the probe is carried to the pair of the cell. -/
theorem carriedAt_testRightUnitor (b : Bool) :
    CarriedAt Y (cellPair₀ Y) (ρ_ (Y.twoLetterWord b)).hom (ρ_ (Y.copyTestWord b)).hom :=
  (carriedAt_pair₀_iff Y _ _).mpr (by cases b <;> kernel_refl)

set_option maxHeartbeats 4000000 in
/-- The inverse left unitor of the square of the probe is carried to the pair of the cell. -/
theorem carriedAt_testLeftUnitorInv (b : Bool) :
    CarriedAt Y (cellPair₀ Y) (λ_ (Y.twoLetterWord b)).inv (λ_ (Y.copyTestWord b)).inv :=
  (carriedAt_pair₀_iff Y _ _).mpr (by cases b <;> kernel_refl)

/-- **The passage of the test through a letter of the wire is carried to the pair of the cell.** -/
theorem carriedAt_testPass_wireLetter (b c : Bool) :
    CarriedAt Y (cellPair₀ Y) (Y.testStrandPass b (wireLetterWord Y c))
      (Y.copyTestPass b UcY[cellPair₀ Y, wireLetterWord Y c]) := by
  rw [Y.testStrandPass_wireLetter b c, Y.testPassMap_eq_comp b c, Y.copyTestPass_wireLetter b c]
  exact CarriedAt.comp Y (cellPair₀ Y)
    (carriedAt_pair₀_whiskerRight Y (carriedAt_pair₀_id_word Y (wireLetterWord Y c)) (Y.carriedAt_testCut b))
    (Y.carriedAt_testPower b c)

/-- **The passage of the test through the empty word is carried to the pair of the cell.** -/
theorem carriedAt_testPass_nil (b : Bool) :
    CarriedAt Y (cellPair₀ Y) (Y.testStrandPass b (wireListWord Y []))
      (Y.copyTestPass b UcY[cellPair₀ Y, wireListWord Y []]) := by
  have e₁ := Y.testStrandPass_unit b
  have e₂ := Y.copyTestPass_unit b
  exact (congrArg₂ (fun g h => CarriedAt Y (cellPair₀ Y) (U := Y.twoLetterWord b ⊗ 𝟙_ _)
      (W := 𝟙_ _ ⊗ Y.twoLetterWord b) g h) e₁ e₂).mpr
    (CarriedAt.comp Y (cellPair₀ Y) (Y.carriedAt_testRightUnitor b)
      (CarriedAt.comp Y (cellPair₀ Y) (Y.carriedAt_testCut b) (Y.carriedAt_testLeftUnitorInv b)))

/-- **The passage of the test through every word of the wire is carried to the pair of the cell** (Lemmas 15.17 and
15.16): by induction on the word, the passages through `W_b ⊗ V` being the cables
`α⁻¹ (p W_b ▷ V) α (W_b ◁ p V) α⁻¹` on both sides. -/
theorem carriedAt_testPass (b : Bool) (l : List Bool) :
    CarriedAt Y (cellPair₀ Y) (Y.testStrandPass b (wireListWord Y l))
      (Y.copyTestPass b UcY[cellPair₀ Y, wireListWord Y l]) := by
  induction l with
  | nil => exact Y.carriedAt_testPass_nil b
  | cons c l ih =>
    have c5 := carriedAt_pair₀_associator_inv Y (U := wireLetterWord Y c) (V := wireListWord Y l)
      (W := Y.twoLetterWord b)
      (carriedAt_pair₀_id_word Y ((wireLetterWord Y c ⊗ wireListWord Y l) ⊗ Y.twoLetterWord b))
    have c4 := carriedAt_pair₀_whiskerLeft Y (X := wireLetterWord Y c)
      (carriedAt_pair₀_id_word Y (wireLetterWord Y c)) ih
    have c3 := carriedAt_pair₀_associator_hom_comp Y (U := wireLetterWord Y c) (V := Y.twoLetterWord b)
      (W := wireListWord Y l) (Z := (wireLetterWord Y c ⊗ wireListWord Y l) ⊗ Y.twoLetterWord b)
      (CarriedAt.comp Y (cellPair₀ Y) c4 c5)
    have c2 := carriedAt_pair₀_whiskerRight Y (X := wireListWord Y l) (carriedAt_pair₀_id_word Y (wireListWord Y l))
      (Y.carriedAt_testPass_wireLetter b c)
    have c1 := carriedAt_pair₀_associator_inv_comp Y (U := Y.twoLetterWord b) (V := wireLetterWord Y c)
      (W := wireListWord Y l) (Z := (wireLetterWord Y c ⊗ wireListWord Y l) ⊗ Y.twoLetterWord b)
      (CarriedAt.comp Y (cellPair₀ Y) c2 c3)
    have e₁ := Y.testStrandPass_tensor b (wireLetterWord Y c) (wireListWord Y l)
    have e₂ := Y.copyTestPass_tensor b UcY[cellPair₀ Y, wireLetterWord Y c] UcY[cellPair₀ Y, wireListWord Y l]
    exact (congrArg₂ (fun g h => CarriedAt Y (cellPair₀ Y)
      (U := Y.twoLetterWord b ⊗ (wireLetterWord Y c ⊗ wireListWord Y l))
      (W := (wireLetterWord Y c ⊗ wireListWord Y l) ⊗ Y.twoLetterWord b) g h) e₁ e₂).mpr c1

without_info_trees
/-- **The transported passage of the test through a word read from the carried strand of the test**: when the carried
strand of the test through the word carried to the pair of the cell carries the strand of the test, the transported
passage `strandGV` of the test is its reading on the pairs. -/
theorem testGV_of_carried (b : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (hII : CarriedAt Y (cellPair₀ Y) (Y.testStrandPass b V) (Y.copyTestPass b (copyWordAt Y (cellPair₀ Y) V))) :
    strandGV Y (Y.twoLetterWord b) V (Y.testStrandPass b V) =
      (((FCTY) (Y.copyTestPass b (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ (Y.copyTestWord b)).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (Y.copyTestWord b) _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)) := by
  have K := transport_read_of_carried Y hII (by exact rfl) (by exact rfl)
    (Y.copyTestPass b (cellWordAtPair Y.M Y.O (cellPair₀ Y) V)) (by exact HEq.rfl)
  have e : strandGV Y (Y.twoLetterWord b) V (Y.testStrandPass b V) =
      reix (cellAppendEquiv Y (Y.twoLetterWord b) V).symm
        (cellAppendEquiv Y V (Y.twoLetterWord b)).symm ((CTY) (Y.testStrandPass b V)) := rfl
  refine e.trans ((congrArg (reix (cellAppendEquiv Y (Y.twoLetterWord b) V).symm
    (cellAppendEquiv Y V (Y.twoLetterWord b)).symm) K.symm).trans
    (submatrix_submatrix_congr _ (funext fun p => Prod.ext rfl ?_) (funext fun p => Prod.ext rfl ?_)))
  · exact (cast_copyBaseEquiv_append_symm Y (cellPair₀ Y) (U₁ := V) (U₂ := Y.twoLetterWord b) rfl rfl rfl p.2).trans
      (congrArg₂ (fun a b' => (copyAppendEquiv Y (copyWordAt Y (cellPair₀ Y) V) (Y.copyTestWord b)).symm (a, b'))
        (cast_eq _ _)
        ((cast_copyBaseEquiv_symm Y (cellPair₀ Y) (U' := Y.twoLetterWord b) rfl rfl p.2.2).trans
          (congrArg _ (cast_eq _ _))))
  · exact (cast_copyBaseEquiv_append_symm Y (cellPair₀ Y) (U₁ := Y.twoLetterWord b) (U₂ := V) rfl rfl rfl p.2).trans
      (congrArg₂ (fun a b' => (copyAppendEquiv Y (Y.copyTestWord b) (copyWordAt Y (cellPair₀ Y) V)).symm (a, b'))
        ((cast_copyBaseEquiv_symm Y (cellPair₀ Y) (U' := Y.twoLetterWord b) rfl rfl p.2.1).trans
          (congrArg _ (cast_eq _ _))) (cast_eq _ _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
