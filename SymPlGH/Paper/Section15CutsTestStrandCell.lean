module

public import SymPlGH.Paper.Section15CutsTestStrandCable
public import SymPlGH.Paper.Section15CutsTestStrandFused
public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPassUnitary
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeUnitConj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCupCap
public import SymPlGH.Evaluation.Odd.Record.CouponsHostLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairSymm

/-!
# Section 15.12, clause (T0) at the cell: the passages of the tests of the cuts through the letters

At the cell of a support pair the test of a side `b` is the realization of the total-zero pair `P_DD` on the square
`P_b P_b` of the probe of the side, twisted to a position of the slot orbit. The lift of the two-letter part passes the
doubled wire (clause (T0)): the square of the probe passes `W` and `Wᵛ` by the power passages of the chain of its side,
which `P_DD` passes (`cellPDDE_passes`).

* `testPassMap`: **the passage of the square of the probe through a letter of the wire, cut by `P_DD`**, a map of
  words over the alphabet of the cell; unitary on the ranges and cut on both sides;
* `testWirePass`: its realization at the record, unitary on the ranges (`testWirePass_unitary`,
  `testWirePass_unitary'`) and cut by the realized test (`testWirePass_supp`);
* `testLetterPass₀`: the passages through all letters of the bent datum, the fused letters read on two wire letters
  (`X.bendWirePass`, as for the host of the cell).
* `testLettersN`, `testStrandN` and their laws: for tests natural for the passages of the extra words
  (`TestNaturals`); `testLetters`, `testStrand`: the same for new codes with their bridges.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The passage through a fused letter is coisometric onto the range of the projection -/

section FusedCoisom

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] (d : SymPlGH.MonoidalDagger 𝒞) {H K K' : 𝒞} {E : H ⟶ H}

/-- **A passage coisometric onto a projection, carried along a unitary map, is coisometric onto the projection.** -/
theorem passAlong_unitary' {P : H ⊗ K ⟶ K ⊗ H} (hP' : d.adjoint P ≫ P = K ◁ E) {φ : K' ⟶ K}
    (hφ : φ ≫ d.adjoint φ = 𝟙 K') (hφ' : d.adjoint φ ≫ φ = 𝟙 K) :
    d.adjoint (passAlong d P φ) ≫ passAlong d P φ = K' ◁ E := by
  unfold passAlong
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hφ', MonoidalCategory.whiskerLeft_id, Category.id_comp,
    reassoc_of% hP', ← whisker_exchange_assoc, ← comp_whiskerRight, hφ, MonoidalCategory.id_whiskerRight,
    Category.comp_id]

end FusedCoisom

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {h : List (Fin R.letters)}
  {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The passage of a host through a fused letter is coisometric onto the range of its projection**: the passages
through the two wire letters are, the projection is idempotent and cuts them, and the identification of the letter
with the wire word is unitary. -/
theorem fusedPassO_unitary' (he : R.OBimod laws e) (hEE : ocomp laws e e = e) {x y c : Fin R.letters}
    (hp : ∀ c, R.OBimod laws (pass c))
    (hsy : ocomp laws (otensor laws (oid laws [y]) e) (ocomp laws (pass y) (otensor laws e (oid laws [y]))) = pass y)
    (hux' : ocomp laws (pass x) (oadj laws (pass x)) = otensor laws (oid laws [x]) e)
    (huy' : ocomp laws (pass y) (oadj laws (pass y)) = otensor laws (oid laws [y]) e)
    {φ : R.OMap [c] [x, y]} (hφ : R.OBimod laws φ) (hφu : ocomp laws (oadj laws φ) φ = oid laws [c])
    (hφu' : ocomp laws φ (oadj laws φ) = oid laws [x, y]) :
    ocomp laws (fusedPassO laws (pass x) (pass y) φ) (oadj laws (fusedPassO laws (pass x) (pass y) φ)) =
      otensor laws (oid laws [c]) e := by
  have hpx := hp x
  have hpy := hp y
  have hf := obimod_fusedPassO laws hpx hpy hφ
  refine wordRd_injective laws (obimod_ocomp hf (obimod_oadj laws hf))
    (obimod_otensor (obimod_oid laws [c]) he) ?_
  rw [wordRd_ocomp laws (obimod_oadj laws hf) hf, wordRd_oadj laws hf, wordRd_otensor_oid_left laws [c] he,
    wordRd_fusedPassO laws hpx hpy hφ]
  have cE := wordRd_idem laws he hEE
  have hrd : ∀ {u v : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v u} {k : R.OMap u u},
      R.OBimod laws f → R.OBimod laws g → R.OBimod laws k → ocomp laws g f = k →
        wordRd laws f ≫ wordRd laws g = wordRd laws k := fun hf' hg' _ hk => by
    rw [← wordRd_ocomp laws hf' hg', hk]
  have cx' := hrd (obimod_oadj laws hpx) hpx (obimod_otensor (obimod_oid laws [x]) he) hux'
  have cy' := hrd (obimod_oadj laws hpy) hpy (obimod_otensor (obimod_oid laws [y]) he) huy'
  rw [wordRd_oadj laws hpx, wordRd_otensor_oid_left laws [x] he] at cx'
  rw [wordRd_oadj laws hpy, wordRd_otensor_oid_left laws [y] he] at cy'
  have hφ1 : wordRd laws φ ≫ (wordDagger laws).adjoint (wordRd laws φ) = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hφu, wordRd_oid]
  have hφ2 : (wordDagger laws).adjoint (wordRd laws φ) ≫ wordRd laws φ = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hφu', wordRd_oid]
  exact passAlong_unitary' (wordDagger laws)
    (SymPlGH.Evaluation.Odd.Structure.cab_unitary' cx' cy' (pass_absorb_left cE (wordRd_pass_supp laws he hp hsy)))
    hφ1 hφ2

/-- A passage cut by an idempotent on both sides absorbs it on its source. -/
theorem pass_proj_of_supp {u w : List (Fin R.letters)} {P : R.OMap u u} {q : R.OMap (u ++ w) (w ++ u)}
    (hP : R.OBimod laws P) (hPP : ocomp laws P P = P)
    (hs : ocomp laws (otensor laws (oid laws w) P) (ocomp laws q (otensor laws P (oid laws w))) = q) :
    ocomp laws q (otensor laws P (oid laws w)) = q := by
  have e : ocomp laws (otensor laws P (oid laws w)) (otensor laws P (oid laws w)) = otensor laws P (oid laws w) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _), hPP, ocomp_oid_right]
  conv_lhs => rw [← hs]
  rw [← ocomp_assoc, ← ocomp_assoc, e, hs]

/-- **The laws of a passage cut by a projection and unitary on the ranges survive a slot twist.** -/
theorem otwist_passLaws (g : R.Perms) {u w : List (Fin R.letters)} {P : R.OMap u u} {q : R.OMap (u ++ w) (w ++ u)}
    (hP : R.OBimod laws P) (hq : R.OBimod laws q)
    (h : ocomp laws (otensor laws (oid laws w) P) (ocomp laws q (otensor laws P (oid laws w))) = q ∧
      ocomp laws (oadj laws q) q = otensor laws P (oid laws w) ∧
      ocomp laws q (oadj laws q) = otensor laws (oid laws w) P) :
    ocomp laws (otensor laws (oid laws w) (otwist laws g P))
        (ocomp laws (otwist laws g q) (otensor laws (otwist laws g P) (oid laws w))) = otwist laws g q ∧
      ocomp laws (oadj laws (otwist laws g q)) (otwist laws g q) = otensor laws (otwist laws g P) (oid laws w) ∧
      ocomp laws (otwist laws g q) (oadj laws (otwist laws g q)) = otensor laws (oid laws w) (otwist laws g P) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have e := congrArg (otwist laws g) h1
    rwa [otwist_ocomp laws g (obimod_otensor (obimod_oid laws w) hP).1, otwist_ocomp laws g hq.1, otwist_otensor,
      otwist_otensor, otwist_oid] at e
  · have e := congrArg (otwist laws g) h2
    rwa [otwist_ocomp laws g (obimod_oadj laws hq).1, otwist_oadj, otwist_otensor, otwist_oid] at e
  · have e := congrArg (otwist laws g) h3
    rwa [otwist_ocomp laws g hq.1, otwist_oadj, otwist_otensor, otwist_oid] at e

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY RNatCell.Notation.EDagY
  RNatCell.Notation.ExtCY_2

set_option hygiene false in
local notation "PEY" => cellPDDE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-! ### The passage of the square of the probe through a letter of the wire, cut by `P_DD` -/

/-- **The passage of the square of the probe of a side through a letter of the wire, cut by the total-zero pair**
(clause (T0)): `(P_DD ▷ W_c) ≫ π_c`, `π_c` the power passage of the chain of the side. -/
def testPassMap (b c : Bool) : Y.twoLetterWord b ⊗ wireLetterWord Y c ⟶ wireLetterWord Y c ⊗ Y.twoLetterWord b :=
  InducedCategory.homMk (((PEY) b ▷ _) ≫ (((ExtCY).side b).powerPassage c 2).map)

/-- The passage of the square of the probe through a letter of the wire, cut by `P_DD`, is actual. -/
theorem testPassMap_actual (b c : Bool) : (Y.testPassMap b c).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ (Y.twoLetterPartHom_actual b))
    (TotalZeroLift.powerPassage_actual (s := (ExtCY).side b) c 2)

theorem testPassMap_adjoint_actual (b c : Bool) :
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testPassMap b c)).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (Y.testPassMap_actual b c)

theorem pdd_passes (b c : Bool) :
    ((PEY) b ▷ (ExtCY).letter c) ≫ (((ExtCY).side b).powerPassage c 2).map =
      (((ExtCY).side b).powerPassage c 2).map ≫ ((ExtCY).letter c ◁ (PEY) b) :=
  cellPDDE_passes Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b c

theorem pdd_idem (b : Bool) : (PEY) b ≫ (PEY) b = (PEY) b :=
  cellPDDE_idem Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

theorem pdd_adj (b : Bool) : (EDagY).adjoint ((PEY) b) = (PEY) b :=
  cellPDDE_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

theorem testPassMap_comp_adjoint (b c : Bool) :
    Y.testPassMap b c ≫ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testPassMap b c) =
      Y.twoLetterPartHom b ⊗ₘ 𝟙 (wireLetterWord Y c) :=
  InducedCategory.hom_ext (cutLetterPass_comp_adjoint (((ExtCY).side b).powerPassage c 2)
    (Y.pdd_idem b)
    (Y.pdd_adj b))

theorem testPassMap_adjoint_comp (b c : Bool) :
    (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testPassMap b c) ≫ Y.testPassMap b c =
      𝟙 (wireLetterWord Y c) ⊗ₘ Y.twoLetterPartHom b :=
  InducedCategory.hom_ext (cutLetterPass_adjoint_comp (((ExtCY).side b).powerPassage c 2)
    (Y.pdd_idem b)
    (Y.pdd_adj b) (Y.pdd_passes b c))

theorem testPassMap_supp (b c : Bool) :
    (Y.twoLetterPartHom b ⊗ₘ 𝟙 (wireLetterWord Y c)) ≫ Y.testPassMap b c ≫
        (𝟙 (wireLetterWord Y c) ⊗ₘ Y.twoLetterPartHom b) = Y.testPassMap b c :=
  InducedCategory.hom_ext (cutLetterPass_supp (((ExtCY).side b).powerPassage c 2)
    (Y.pdd_idem b) (Y.pdd_passes b c))

/-! ### B2 at the passages of the square of the probe -/

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The tensor of units of `Pⁿ` flips through the power passage** when the unit of the probe flips through the
passage of the probe. -/
theorem powerPassage_unitFlip {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : SymPlGH.MonoidalDagger 𝒞} {act : ActualClass d} {Dc : ChainData d act}
    (s : Dc.ProbeSide) (c : Bool)
    (hu : Detectors.ObjNatural (Passage.ofUnit (Dc.letter c)) (s.letterPassage c) s.probe.unit) :
    ∀ n, Detectors.ObjNatural (Passage.ofUnit (Dc.letter c)) (s.powerPassage c n) (s.unitPow n)
  | 0 => Detectors.ObjNatural.id _
  | n + 1 => (Detectors.ObjNatural.leftUnitor_inv (Passage.ofUnit (Dc.letter c))).comp
      (Detectors.ObjNatural.tensor hu (powerPassage_unitFlip s c hu n))

/-- **The tensor of the units of the probe** as a state of the square of the probe. -/
abbrev testUnit (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.twoLetterWord b :=
  (λ_ _).inv ≫ (probeLetterUnit (Y := Y) b ⊗ₘ ((λ_ _).inv ≫ (probeLetterUnit (Y := Y) b ⊗ₘ 𝟙 _)))

set_option maxHeartbeats 1600000 in
theorem testUnit_hom (b : Bool) : (Y.testUnit b).hom = ((ExtCY).side b).unitPow 2 := rfl

theorem testUnit_actual (b : Bool) : (Y.testUnit b).hom ∈ (EActY).actual :=
  (Y.testUnit_hom b).symm ▸ (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    (actual_tensorHom_mem (EActY) (Y.probeUnit_actual b)
      ((EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
        (actual_tensorHom_mem (EActY) (Y.probeUnit_actual b) ((EActY).id_mem _))))

/-- The empty state of the empty word factors. -/
theorem cutState_unitNil : CutState (Y := Y) (𝟙 (𝟙_ (Detectors.Alpha.AWords (LObjY)))) := by
  refine ⟨𝟙 _, 𝟙 _, ?_, tfix_id (extCoiso_empty _), fun y => ?_, (EActY).id_mem _, Category.id_comp _⟩
  · exact ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans (rproj_unit Y)).trans (Category.id_comp _).symm
  · unfold Passage.Transparent
    change (ρ_ _).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv = (λ_ _).inv ≫ 𝟙 _ ▷ _
    simp

theorem cutState_testUnit (b : Bool) : CutState (Y := Y) (Y.testUnit b) :=
  (cutState_probeUnit b).tensor ((cutState_probeUnit b).tensor (Y.cutState_unitNil))

theorem testUnit_gram (b : Bool) :
    (Y.testUnit b).hom ≫ (EDagY).adjoint (Y.testUnit b).hom = ((cellVacSupport Y.M b : ℂ) ^ 2) • 𝟙 _ := by
  rw [Y.testUnit_hom b]
  exact Detectors.Alpha.ProbeSide.unitPow_gram _ (Y.probeUnit_gram b) 2

theorem pdd_unit (b : Bool) : ((ExtCY).side b).unitPow 2 ≫ (PEY) b = ((ExtCY).side b).unitPow 2 :=
  cellPDDE_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

theorem testUnit_flip (b c : Bool) :
    (((ExtCY).side b).unitPow 2 ▷ (ExtCY).letter c) ≫ (((ExtCY).side b).powerPassage c 2).map =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((ExtCY).letter c ◁ ((ExtCY).side b).unitPow 2) := by
  have hu : Detectors.ObjNatural (Passage.ofUnit ((ExtCY).letter c)) (((ExtCY).side b).letterPassage c)
      ((ExtCY).side b).probe.unit := by
    cases c
    · exact (Detectors.unitFlip_iff _ _).1 (Detectors.Alpha.side_laws (ExtCY) b).unitW
    · exact (Detectors.unitFlip_iff _ _).1 (Detectors.Alpha.side_laws (ExtCY) b).unitWd
  have h := RNatCell.powerPassage_unitFlip ((ExtCY).side b) c hu 2
  unfold Detectors.ObjNatural Passage.ofUnit at h
  simpa only [Category.assoc] using h

set_option maxHeartbeats 1600000 in
/-- **B2 at the passage of the square of the probe through a letter, cut by `P_DD`** (Lemma 15.16): the anchors
`u ⊗ σ → σ ⊗ u`, `u` the tensor of the units, fixed by `P_DD`. -/
theorem conjLift_testPass (b c : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (Y.testPassMap b c)) := by
  have hanc : ((λ_ _).inv ≫ (Y.testUnit b ⊗ₘ wireLetterState (Y := Y) c)) ≫ Y.testPassMap b c =
      (λ_ _).inv ≫ (wireLetterState (Y := Y) c ⊗ₘ Y.testUnit b) :=
    InducedCategory.hom_ext (by
      have := pass_anchor (Y.pdd_unit b) (Y.testUnit_flip b c) (Detectors.Alpha.wireState (ExtCY) c)
      rw [← Y.testUnit_hom b] at this
      exact this)
  have hback : ((λ_ _).inv ≫ (wireLetterState (Y := Y) c ⊗ₘ Y.testUnit b)) ≫
      ((wireLetterRetr (Y := Y) c ⊗ₘ (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testUnit b)) ≫
        (λ_ _).hom) = ((cellVacSupport Y.M b : ℂ) ^ 2) • 𝟙 _ :=
    InducedCategory.hom_ext (tensor_states_back (Detectors.Alpha.wireState_retr c) (Y.testUnit_gram b))
  have hract : (onePairRead Y).act (Y.realizeWire ((wireLetterRetr (Y := Y) c ⊗ₘ
      (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (Y.testUnit b)) ≫ (λ_ _).hom)) :=
    realizeWire_act' ((EActY).comp_mem (actual_tensorHom_mem (EActY) (wireLetterRetr_actual c)
      ((EActY).adjoint_mem (Y.testUnit_actual b))) ((EActY).leftUnitor_mem _))
  exact conjLift_of_conjAnchor Y (realizeWire_act' (Y.testPassMap_actual b c)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire hanc))
    (conjAnc_of_retract ((Y.cutState_testUnit b).tensor (cutState_wireLetter c)).conj_nat
      ((cutState_wireLetter c).tensor (Y.cutState_testUnit b)).conj_nat hract
      (pow_ne_zero 2 (Y.vacSupport_ne b)) (realizeWire_back hback))

/-- **The passages of the square of the probe through `W` and `Wᵛ`, with the total-zero pair** (`LetterPasses`): the
power passages of the chain of the side, natural for `P_DD` (`cellPDDE_passes`), the passage through `Wᵛ` the genuine
mate of that through `W`; the product and the unit are zero. -/
def testLetterPasses (b : Bool) :
    LetterPasses (AlphY) (Y.twoLetterWord b) (Y.twoLetterPartHom b).hom (Y.twoLetterPartHom b).hom
      (0 : Y.twoLetterWord b ⊗ Y.twoLetterWord b ⟶ Y.twoLetterWord b).hom
      (0 : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.twoLetterWord b).hom where
  pass c := ((ExtCY).side b).powerPassage c 2
  pass_actual c := TotalZeroLift.powerPassage_actual (s := (ExtCY).side b) c 2
  natE c := Y.pdd_passes b c
  natPi c := Y.pdd_passes b c
  natMul c := by
    show ((0 : Y.twoLetterWord b ⊗ Y.twoLetterWord b ⟶ Y.twoLetterWord b).hom ▷ _) ≫ _ = _ ≫ (_ ◁ (0 : Y.twoLetterWord b ⊗ Y.twoLetterWord b ⟶ Y.twoLetterWord b).hom)
    simp
  natUnit c := by
    show ((0 : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.twoLetterWord b).hom ▷ _) ≫ _ = _ ≫ _ ≫ (_ ◁ (0 : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.twoLetterWord b).hom)
    simp
  mate := (Detectors.Alpha.cupPasses_iff _ _ _).2
    (Detectors.Alpha.cup_transparent_power (D := ExtCY) (S := (ExtCY).side) b 2)

/-- The cut passage of the test package is the passage of the square of the probe cut by `P_DD`. -/
theorem cellPassMap_testLetterPasses (b c : Bool) : cellPassMap Y (Y.testLetterPasses b) c = Y.testPassMap b c := rfl

/-! ### The realization at the record -/

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

/-- **The passage of the realized test through a record letter of the wire** (clause (T0)): the realization of the
passage of the square of the probe, cut by `P_DD`, in the coordinates of the juxtaposed record words. -/
def testWirePass (b c : Bool) :
    (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ cellWord Y N R' X E (wireLetterWord Y c))
      (cellWord Y N R' X E (wireLetterWord Y c) ++ cellWord Y N R' X E (Y.twoLetterWord b)) :=
  realNatAt Y N R' X E hK hO (Y.testPassMap b c) (Y.testPassMap_actual b c)
    (passSrcIdx Y N R' X E (Y.twoLetterWord b) c) (passTgtIdx Y N R' X E (Y.twoLetterWord b) c)

/-- **The passage of the realized test is unitary on the range of the test beside the letter**: `p† p = P ⊗ 1`. -/
theorem testWirePass_unitary (b c : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (Y.testWirePass N R' X E hK hO b c))
        (Y.testWirePass N R' X E hK hO b c) =
      RecordDatum.otensor (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c))) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y c)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y (Y.twoLetterPartHom_actual b) h1
  exact (congrArg (fun A => RecordDatum.ocomp (RLaws) A (Y.testWirePass N R' X E hK hO b c))
    (oadj_realNatAt Y N R' X E hK hO (Y.testPassMap_actual b c) (Y.testPassMap_adjoint_actual b c) _ _)).trans
    ((ocomp_realNatAt Y N R' X E hK hO (Y.testPassMap_actual b c) (Y.testPassMap_adjoint_actual b c)
      (passSrcIdx Y N R' X E (Y.twoLetterWord b) c) (passTgtIdx Y N R' X E (Y.twoLetterWord b) c)
      (passSrcIdx Y N R' X E (Y.twoLetterWord b) c)).trans
    ((realNatAt_congr Y N R' X E hK hO (Y.testPassMap_comp_adjoint b c) _ hT _ _).trans
    ((otensor_realNat_eq_realNatAt Y N R' X E hK hO (Y.twoLetterPartHom_actual b) h1).symm.trans
      (congrArg (RecordDatum.otensor (RLaws) (Y.twoLetterPartReal N R' X E hK hO b))
        (realNat_id_wireLetter Y N R' X E hK hO c h1)))))

/-- **The passage of the realized test is unitary on the range of the test on the other side**: `p p† = 1 ⊗ P`. -/
theorem testWirePass_unitary' (b c : Bool) :
    RecordDatum.ocomp (RLaws) (Y.testWirePass N R' X E hK hO b c)
        (RecordDatum.oadj (RLaws) (Y.testWirePass N R' X E hK hO b c)) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c)))
        (Y.twoLetterPartReal N R' X E hK hO b) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y c)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y h1 (Y.twoLetterPartHom_actual b)
  exact (congrArg (RecordDatum.ocomp (RLaws) (Y.testWirePass N R' X E hK hO b c))
    (oadj_realNatAt Y N R' X E hK hO (Y.testPassMap_actual b c) (Y.testPassMap_adjoint_actual b c) _ _)).trans
    ((ocomp_realNatAt Y N R' X E hK hO (Y.testPassMap_adjoint_actual b c) (Y.testPassMap_actual b c)
      (passTgtIdx Y N R' X E (Y.twoLetterWord b) c) (passSrcIdx Y N R' X E (Y.twoLetterWord b) c)
      (passTgtIdx Y N R' X E (Y.twoLetterWord b) c)).trans
    ((realNatAt_congr Y N R' X E hK hO (Y.testPassMap_adjoint_comp b c) _ hT _ _).trans
    ((otensor_realNat_eq_realNatAt Y N R' X E hK hO h1 (Y.twoLetterPartHom_actual b)).symm.trans
      (congrArg (fun A => RecordDatum.otensor (RLaws) A (Y.twoLetterPartReal N R' X E hK hO b))
        (realNat_id_wireLetter Y N R' X E hK hO c h1)))))

/-- **The passage of the realized test is cut by the realized test on both sides.** -/
theorem testWirePass_supp (b c : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws)
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c))) (Y.twoLetterPartReal N R' X E hK hO b))
      (RecordDatum.ocomp (RLaws) (Y.testWirePass N R' X E hK hO b c)
        (RecordDatum.otensor (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c))))) =
      Y.testWirePass N R' X E hK hO b c := by
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y c)) ∈ (EActY).actual := (EActY).id_mem _
  have hL := actual_tensorHom_cell Y (Y.twoLetterPartHom_actual b) h1
  have hR := actual_tensorHom_cell Y h1 (Y.twoLetterPartHom_actual b)
  have eL : RecordDatum.otensor (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)
      (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c))) =
      realNatAt Y N R' X E hK hO (Y.twoLetterPartHom b ⊗ₘ 𝟙 (wireLetterWord Y c)) hL
        (passSrcIdx Y N R' X E (Y.twoLetterWord b) c) (passSrcIdx Y N R' X E (Y.twoLetterWord b) c) :=
    (congrArg (RecordDatum.otensor (RLaws) (Y.twoLetterPartReal N R' X E hK hO b))
      (realNat_id_wireLetter Y N R' X E hK hO c h1).symm).trans
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (Y.twoLetterPartHom_actual b) h1)
  have eR : RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y c)))
      (Y.twoLetterPartReal N R' X E hK hO b) =
      realNatAt Y N R' X E hK hO (𝟙 (wireLetterWord Y c) ⊗ₘ Y.twoLetterPartHom b) hR
        (passTgtIdx Y N R' X E (Y.twoLetterWord b) c) (passTgtIdx Y N R' X E (Y.twoLetterWord b) c) :=
    (congrArg (fun A => RecordDatum.otensor (RLaws) A (Y.twoLetterPartReal N R' X E hK hO b))
      (realNat_id_wireLetter Y N R' X E hK hO c h1).symm).trans
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO h1 (Y.twoLetterPartHom_actual b))
  have hgL := (EActY).comp_mem hL (Y.testPassMap_actual b c)
  refine (congrArg₂ (RecordDatum.ocomp (RLaws)) eR (congrArg (RecordDatum.ocomp (RLaws)
    (Y.testWirePass N R' X E hK hO b c)) eL)).trans ?_
  refine (congrArg (RecordDatum.ocomp (RLaws) _) (ocomp_realNatAt Y N R' X E hK hO hL
    (Y.testPassMap_actual b c) (passSrcIdx Y N R' X E (Y.twoLetterWord b) c)
    (passSrcIdx Y N R' X E (Y.twoLetterWord b) c) (passTgtIdx Y N R' X E (Y.twoLetterWord b) c))).trans ?_
  refine (ocomp_realNatAt Y N R' X E hK hO hgL hR (passSrcIdx Y N R' X E (Y.twoLetterWord b) c)
    (passTgtIdx Y N R' X E (Y.twoLetterWord b) c) (passTgtIdx Y N R' X E (Y.twoLetterWord b) c)).trans ?_
  exact realNatAt_congr Y N R' X E hK hO ((Category.assoc _ _ _).trans (Y.testPassMap_supp b c)) _
    (Y.testPassMap_actual b c) _ _

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

variable (UL : Matrix (Fin q) (Fin q) X.L.K)

/-- **The passage of the realized test of a side through every letter of the bent datum** (clause (T0)): through the
wire letters the realized cut passages of the square of the probe; through each fused letter the cable of the
passages through its two wire letters, transported along the reading of the letter (as for the host of the cell). -/
abbrev testLetterPass₀ (b : Bool) (c : Fin (Rn).letters) :
    (Rb).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c]) ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)) :=
  X.bendWirePass R' E UL (Y.testWirePass N R' X E hK hO b false) (Y.testWirePass N R' X E hK hO b true) c

end Frame

/-! ### The passages of the tests are bimodule maps, for tests natural for the passages of the extra words -/

section Bridges

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

/-- **The realized transport of the passage of the square of the probe, cut by `P_DD`, is natural for the passages of
the extra words**, from B2 and the bridges of the new codes. -/
theorem cellNatural_testPassN (hbr : Y.TestNaturals Dt L R' X E) (b c : Bool) :
    CellNatural Y (openedNewCodes Dt L) R' X E (Y.testPassMap b c) :=
  hbr.lift (Y.testPassMap_actual b c) (Y.conjLift_testPass b c)

/-- **The passage of the realized test is the realization of the cut passage along the identifications of the
juxtaposed record words.** -/
theorem testWirePass_eq_ocast (b c : Bool) :
    Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b c =
      RecordDatum.ocast (Rn)
        (List.map_append (f := X.cellWireLetter R' E) (l₁ := (AlphY).rword (Y.twoLetterWord b))
          (l₂ := (AlphY).rword (wireLetterWord Y c)))
        (List.map_append (f := X.cellWireLetter R' E) (l₁ := (AlphY).rword (wireLetterWord Y c))
          (l₂ := (AlphY).rword (Y.twoLetterWord b)))
        (realNat Y (openedNewCodes Dt L) R' X E hK hO (Y.testPassMap b c) (Y.testPassMap_actual b c)) := by
  have h1 := ocast_realNatAt Y (openedNewCodes Dt L) R' X E hK hO (Y.testPassMap b c) (Y.testPassMap_actual b c)
    (List.map_append (f := X.cellWireLetter R' E) (l₁ := (AlphY).rword (Y.twoLetterWord b))
      (l₂ := (AlphY).rword (wireLetterWord Y c)))
    (List.map_append (f := X.cellWireLetter R' E) (l₁ := (AlphY).rword (wireLetterWord Y c))
      (l₂ := (AlphY).rword (Y.twoLetterWord b)))
    (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b ⊗ wireLetterWord Y c))
    (cellWordEquiv Y (openedNewCodes Dt L) R' X E (wireLetterWord Y c ⊗ Y.twoLetterWord b))
  unfold testWirePass realNatAt at *
  unfold realNat realMat
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G
    (openedNewCodes Dt L).mixed Cd Y.O R') (realize_hm (openedNewCodes Dt L) R' X E) hK
    (oldUnitCol_overL Y (openedNewCodes Dt L) R' X hO)
    (appendIdx_cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b) (wireLetterWord Y c))
    (appendIdx_cellWordEquiv Y (openedNewCodes Dt L) R' X E (wireLetterWord Y c) (Y.twoLetterWord b)) rfl _ _).trans
    h1.symm

/-- **The passage of the realized test through a letter of the wire is an opened bimodule map.** -/
theorem obimod_testWirePassN (hbr : Y.TestNaturals Dt L R' X E) (b c : Bool) :
    (Rn).OBimod (RLaws) (Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b c) :=
  (congrArg (fun f => (Rn).OBimod (RLaws) f) (Y.testWirePass_eq_ocast Dt L R' X E hK hO b c)).mpr
    (RecordDatum.obimod_ocast _ _ (obimod_realNat Y (openedNewCodes Dt L) R' X E hK hO (Y.testPassMap_actual b c)
      (Y.cellNatural_testPassN Dt L R' X E  hbr b c)))

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "PR" => Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO

set_option hygiene false in
local notation "TP" => Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL

variable (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hbr : Y.TestNaturals Dt L R' X E)

include hper h₁ h₂ hUL hbr in
/-- **The passages of the realized test through all letters of the bent datum are bimodule maps.** -/
theorem obimod_testLetterPass₀N (b : Bool) (c : Fin (Rn).letters) : (Rb).OBimod (lawsb) ((TP) b c) :=
  X.obimod_bendWirePass R' E UL hper h₁ h₂ hUL
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_testWirePassN Dt L R' X E hK hO hbr b false))
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_testWirePassN Dt L R' X E hK hO hbr b true)) c

/-- **The laws of the passages of the realized test through the wire letters**: cut by the test on both sides,
unitary on the ranges. -/
theorem testLetterPass₀_wire (b : Bool) (c : Fin (Rn).letters) (hc : X.WireLetter R' E c) :
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b))
        (RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]))) =
      (TP) b c ∧
    RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) ((TP) b c)) ((TP) b c) =
      RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]) ∧
    RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.oadj (lawsb) ((TP) b c)) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b) := by
  rcases hc with rfl | rfl
  · exact ⟨Y.testWirePass_supp (openedNewCodes Dt L) R' X E hK hO b false,
      Y.testWirePass_unitary (openedNewCodes Dt L) R' X E hK hO b false,
      Y.testWirePass_unitary' (openedNewCodes Dt L) R' X E hK hO b false⟩
  · exact ⟨Y.testWirePass_supp (openedNewCodes Dt L) R' X E hK hO b true,
      Y.testWirePass_unitary (openedNewCodes Dt L) R' X E hK hO b true,
      Y.testWirePass_unitary' (openedNewCodes Dt L) R' X E hK hO b true⟩

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL hbr in
/-- **The laws of the passages of the realized test through every letter of the bent datum**: cut by the test on both
sides, unitary on the ranges; through a fused letter by the laws of the cable along the unitary reading. -/
theorem testLetterPass₀_lawsN (b : Bool) (c : Fin (Rn).letters) :
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b))
        (RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]))) =
      (TP) b c ∧
    RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) ((TP) b c)) ((TP) b c) =
      RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]) ∧
    RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.oadj (lawsb) ((TP) b c)) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b) := by
  by_cases hc : X.WireLetter R' E c
  · exact Y.testLetterPass₀_wire Dt L R' X E hK hO UL b c hc
  obtain ⟨x, y, φ, hx, hy, hφ, hφu, hφu', -, heq⟩ := X.bendWirePass_fused R' E UL hper h₁ h₂ hU hUL
    (pw := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b false)
    (pwd := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b true) c hc
  have he : (Rb).OBimod (lawsb) ((PR) b) :=
    obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hbr b)
  have hEE : RecordDatum.ocomp (lawsb) ((PR) b) ((PR) b) = (PR) b :=
    Y.twoLetterPartReal_idem (openedNewCodes Dt L) R' X E hK hO b
  have hp := Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL hbr b
  have lx := Y.testLetterPass₀_wire Dt L R' X E hK hO UL b x hx
  have ly := Y.testLetterPass₀_wire Dt L R' X E hK hO UL b y hy
  have heq' : (TP) b c = RecordDatum.fusedPassO (lawsb) ((TP) b x) ((TP) b y) φ := heq
  rw [heq']
  refine ⟨RecordDatum.fusedPassO_supp he hEE hp lx.1 ly.1 hφ,
    RecordDatum.fusedPassO_unitary he hEE hp lx.1 lx.2.1 lx.2.2 ly.2.1 hφ hφu hφu',
    RecordDatum.fusedPassO_unitary' he hEE hp ly.1 lx.2.2 ly.2.2 hφ hφu hφu'⟩

include hper h₁ h₂ hU hUL in
/-- **The passages of the tests of the cuts through the letters** (clause (T0)): at the position of a test the slot
twist of the passages of the realized test of its side. -/
def testLettersN (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.TestLetters (Y.twoLetterTestsN Dt L R' X E hK hO hbr O) where
  pass i c := RecordDatum.SlotOrbit.mapAt (lawsb) O ((TP) i.2 c) i.1
  obimod i c := RecordDatum.obimod_otwist (lawsb) _ (Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL hbr i.2 c)
  proj_idem := Y.twoLetterTests_idemN Dt L R' X E hK hO hbr O
  in_proj i c := by
    have hP : (Rb).OBimod (lawsb) ((Y.twoLetterTestsN Dt L R' X E hK hO hbr O).proj i) :=
      (Y.twoLetterTestsN Dt L R' X E hK hO hbr O).obimod i
    have hl := RecordDatum.otwist_passLaws (laws := lawsb) (O.shift i.1)
      (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hbr i.2))
      (Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL hbr i.2 c)
      (Y.testLetterPass₀_lawsN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr i.2 c)
    exact RecordDatum.pass_proj_of_supp hP (Y.twoLetterTests_idemN Dt L R' X E hK hO hbr O i) hl.1
  unitary i c :=
    (RecordDatum.otwist_passLaws (laws := lawsb) (O.shift i.1)
      (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hbr i.2))
      (Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL hbr i.2 c)
      (Y.testLetterPass₀_lawsN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr i.2 c)).2

/-- **The strand of the tests of the cuts through the record words** (clause (T0)): the cable of the passages of the
tests through the letters. -/
def testStrandN (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.TestStrand (Y.twoLetterTestsN Dt L R' X E hK hO hbr O) :=
  (Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr O).strand

set_option hygiene false in
local notation "fw" => RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)

/-- The cup of a fused letter passed by a cable of passages through the letters of the datum with the wire, from the
cups of the two wire letters, when the passage through the fused letter is the transported cable. -/
theorem letterCable_fusedCup_of {h : List (Fin (Rn).letters)} {e : (Rn).OMap h h}
    {pass : ∀ c, (Rn).OMap (h ++ [c]) ([c] ++ h)} (he₀ : (Rn).OBimod (RLaws) e) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (hEE : RecordDatum.ocomp (RLaws) e e = e)
    (hs : ∀ c, RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [c]) e)
      (RecordDatum.ocomp (RLaws) (pass c) (RecordDatum.otensor (RLaws) e (RecordDatum.oid (RLaws) [c]))) = pass c)
    (j : Fin 2) {φ : (Rn).OMap [fw j] [RecordDatum.wireDual, RecordDatum.wire]} (hφ : (Rn).OBimod (RLaws) φ)
    (hφu : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) φ) φ = RecordDatum.oid (RLaws) [fw j])
    (hf : pass (fw j) = RecordDatum.fusedPassO (RLaws) (pass RecordDatum.wireDual) (pass RecordDatum.wire) φ)
    (hcarry : RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) φ φ) (RecordDatum.ocup (RLaws) (fw j)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [RecordDatum.wireDual])
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) RecordDatum.wire)
          (RecordDatum.oid (RLaws) [(Rn).dual RecordDatum.wireDual])))
        (RecordDatum.ocup (RLaws) RecordDatum.wireDual))
    (hx : RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) e pass
        [RecordDatum.wireDual, (Rn).dual RecordDatum.wireDual])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) h) (RecordDatum.ocup (RLaws) RecordDatum.wireDual)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) RecordDatum.wireDual) e))
    (hy : RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) e pass
        [RecordDatum.wire, (Rn).dual RecordDatum.wire])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) h) (RecordDatum.ocup (RLaws) RecordDatum.wire)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) RecordDatum.wire) e)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) e pass [fw j, (Rn).dual (fw j)])
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) h) (RecordDatum.ocup (RLaws) (fw j))) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (fw j)) e) :=
  RecordDatum.letterCable_fused_cup he₀ hp hEE hs (x := RecordDatum.wireDual) (y := RecordDatum.wire) hφ hφ hφu hφu
    hf hf (RecordDatum.obimod_ocup (RLaws) _) hcarry hx hy

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL hbr in
/-- **The cable of the passages of the realized test passes the cup of every letter** (clause (T0) and Lemma 15.17), at
the datum with the wire: the wire letters by the mate of the power passages and the snake identities, the fused letters
by the nested cups of their wire words. -/
theorem testLetterPass₀_cupN (b : Bool) (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) ((PR) b) ((TP) b) [c, (Rn).dual c])
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y (openedNewCodes Dt L) R' X E
          (Y.twoLetterWord b))) (RecordDatum.ocup (RLaws) c)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) c) ((PR) b)) := by
  have hp : ∀ c, (Rn).OBimod (RLaws) ((TP) b c) := fun c =>
    X.unbend_obimod E false (Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL hbr b c)
  have hpass' : ∀ c', (TP) b (X.cellWireLetter R' E c') =
      Y.hostWirePassOf (openedNewCodes Dt L) R' X E hK hO (Y.testLetterPasses b) (Y.twoLetterPartHom_actual b) c' :=
    fun c' => by cases c' <;> rfl
  have he₀ : (Rn).OBimod (RLaws) ((PR) b) := Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hbr b
  have hEE := Y.twoLetterPartReal_idem (openedNewCodes Dt L) R' X E hK hO b
  have hEa := Y.twoLetterPartReal_adj (openedNewCodes Dt L) R' X E hK hO b
  have hsw : ∀ c', RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws)
      (RecordDatum.oid (RLaws) [X.cellWireLetter R' E c']) ((PR) b))
      (RecordDatum.ocomp (RLaws) ((TP) b (X.cellWireLetter R' E c')) (RecordDatum.otensor (RLaws) ((PR) b)
        (RecordDatum.oid (RLaws) [X.cellWireLetter R' E c']))) = (TP) b (X.cellWireLetter R' E c') := fun c' => by
    cases c' <;> exact Y.testWirePass_supp (openedNewCodes Dt L) R' X E hK hO b _
  have huw : ∀ c', RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) ((TP) b (X.cellWireLetter R' E c')))
      ((TP) b (X.cellWireLetter R' E c')) =
      RecordDatum.otensor (RLaws) ((PR) b) (RecordDatum.oid (RLaws) [X.cellWireLetter R' E c']) := fun c' => by
    cases c' <;> exact Y.testWirePass_unitary (openedNewCodes Dt L) R' X E hK hO b _
  have huw' : ∀ c', RecordDatum.ocomp (RLaws) ((TP) b (X.cellWireLetter R' E c'))
      (RecordDatum.oadj (RLaws) ((TP) b (X.cellWireLetter R' E c'))) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [X.cellWireLetter R' E c']) ((PR) b) := fun c' => by
    cases c' <;> exact Y.testWirePass_unitary' (openedNewCodes Dt L) R' X E hK hO b _
  have hs : ∀ c, RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [c]) ((PR) b))
      (RecordDatum.ocomp (RLaws) ((TP) b c) (RecordDatum.otensor (RLaws) ((PR) b) (RecordDatum.oid (RLaws) [c]))) =
      (TP) b c := fun c => (Y.testLetterPass₀_lawsN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr b c).1
  have hsn := X.adjoinWireDatum_snake R' E
  have hpiv := X.cellWireLetter_pivot R' E
  have hwc := letterCable_wire_cup_of Y (openedNewCodes Dt L) R' X E hK hO (Y.testLetterPasses b) ((TP) b) hp
    (Y.twoLetterPartHom_actual b) (Y.twoLetterPartHom_idem b) hpass' he₀ hEE hsw
  have hwdc := letterCable_wireDual_cup_of Y (openedNewCodes Dt L) R' X E hK hO (Y.testLetterPasses b) hsn ((TP) b) hp
    (Y.twoLetterPartHom_actual b) (Y.twoLetterPartHom_idem b) hpass' he₀ hEE hEa hsw huw huw' hpiv
  have hf0 := X.bendWirePass_fused0 R' E UL (pw := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b false)
    (pwd := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b true)
  have hf1 := X.bendWirePass_fused1 R' E UL (pw := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b false)
    (pwd := Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b true)
  have hf0' : (TP) b (fw (0 : Fin 2)) = RecordDatum.fusedPassO (RLaws) ((TP) b RecordDatum.wireDual)
      ((TP) b RecordDatum.wire) (X.fusedWireIso E (RLaws)) :=
    hf0.trans (RecordDatum.fusedPassO_withCoupons (RLaws) (X.bendWireDatum E false).coupons
      (X.bendWireDatum E false).couponIn (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _ _ _)
  have hf1' : (TP) b (fw (1 : Fin 2)) = RecordDatum.fusedPassO (RLaws) ((TP) b RecordDatum.wireDual)
      ((TP) b RecordDatum.wire) (X.fusedSourceIso R' E (RLaws) UL) :=
    hf1.trans (RecordDatum.fusedPassO_withCoupons (RLaws) (X.bendWireDatum E false).coupons
      (X.bendWireDatum E false).couponIn (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _ _ _)
  clear hf0 hf1
  rcases X.wireDatum_letters_cases R' E c with rfl | rfl | rfl | rfl
  · exact hwdc
  · exact hwc
  · exact letterCable_fusedCup_of (Dt := Dt) (L := L) (R' := R') (X := X) (E := E) (pass := (TP) b) he₀ hp hEE hs 0 (X.obimod_fusedWireIso E (RLaws))
      (X.fusedWireIso_adj_comp E (RLaws)) hf0' (X.fusedWireIso_carry E) hwc hwdc
  · exact letterCable_fusedCup_of (Dt := Dt) (L := L) (R' := R') (X := X) (E := E) (pass := (TP) b) he₀ hp hEE hs 1
      (X.obimod_fusedSourceIso R' E (RLaws) hper h₁ h₂ hUL) (X.fusedSourceIso_adj_comp R' E (RLaws) hU hUL) hf1'
      (X.fusedSourceIso_carry R' E hU hUL) hwc hwdc

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The strand of the tests of the cuts passes the cup of every letter** (clause (T0), eq. (15.cuppass)): at the base
by the mate of the power passages and the nested cups of the fused letters, at the bent datum as at the datum with the
wire, and at every position since the slot twists fix the cups. -/
theorem testStrand_nat_ocupN (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool) (c : Fin (Rb).letters) :
    (Y.testStrandN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr O).Nat i (RecordDatum.ocup (lawsb) c) := by
  apply Paper.Section15Steps.TestLetters.nat_ocup_of
  have he : (Rb).OBimod (lawsb) ((PR) i.2) :=
    obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartRealN Dt L R' X E hK hO hbr i.2)
  have hb := (X.bendWire_cupLaw_iff E false ((PR) i.2) ((TP) i.2) c).2
    (Y.testLetterPass₀_cupN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr i.2 c)
  have e := congrArg (RecordDatum.otwist (lawsb) (O.shift i.1)) hb
  rw [RecordDatum.otwist_ocomp (lawsb) _ (RecordDatum.leftLinear_letterCable (lawsb) he.1 _ _),
    RecordDatum.otwist_letterCable, RecordDatum.otwist_otensor, RecordDatum.otwist_oid, RecordDatum.otwist_ocup,
    RecordDatum.otwist_ocast, RecordDatum.otwist_otensor, RecordDatum.otwist_ocup] at e
  exact e

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The passages of the tests through the fused letters are the transports of those through their words of wire
letters** (Lemma 15.17), for the readings of the letters on words of wire letters at the bent datum. -/
theorem testLetters_fusedPassesN (O : RecordDatum.SlotOrbit (Rb)) (Xv : RecordDatum.RecordVacua (lawsb))
    (h2 : ∀ v, Xv.pass v (fw (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Xv.pass v (fw (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL)) :
    (Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr O).FusedPasses
      (X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3) := by
  intro i c
  set P := Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL hbr O with hP
  have key : ∀ {x y c : Fin (Rn).letters} {φ : (Rb).OMap [c] [x, y]}, (Rb).OBimod (lawsb) φ →
      P.pass i c = RecordDatum.fusedPassO (lawsb) (P.pass i x) (P.pass i y) φ →
      RecordDatum.wordRd (lawsb) (P.pass i c) = passAlong (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wcable (lawsb) (𝟙 (⟨_⟩ : RecordDatum.WordCat (lawsb)))
          (fun d => RecordDatum.wordRd (lawsb) (P.pass i d)) [x, y]) (RecordDatum.wordRd (lawsb) φ) :=
    fun hφ hc => by
      rw [hc, RecordDatum.wordRd_fusedPassO (lawsb) (P.obimod i _) (P.obimod i _) hφ, RecordDatum.wcable_one_pair]
  have tw : ∀ {c : Fin (Rn).letters} {φ : (Rb).OMap [c] [RecordDatum.wireDual, RecordDatum.wire]},
      (∀ g, RecordDatum.otwist (lawsb) g φ = φ) →
      (TP) i.2 c = RecordDatum.fusedPassO (lawsb) ((TP) i.2 RecordDatum.wireDual) ((TP) i.2 RecordDatum.wire) φ →
      P.pass i c = RecordDatum.fusedPassO (lawsb) (P.pass i RecordDatum.wireDual) (P.pass i RecordDatum.wire) φ :=
    fun hg hc => by
      show RecordDatum.otwist (lawsb) _ ((TP) i.2 _) = _
      rw [hc, RecordDatum.otwist_fusedPassO (lawsb) _ (hg _)]
      rfl
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => m.elim0) l) b)
    j) c
  · show _ = passAlong _ (RecordDatum.wcable (lawsb) _ _ [_]) (RecordDatum.wordRd (lawsb) (RecordDatum.oid (lawsb) _))
    rw [RecordDatum.wordRd_oid, passAlong_id, RecordDatum.wcable_one_single]
  · show _ = passAlong _ (RecordDatum.wcable (lawsb) _ _ [_]) (RecordDatum.wordRd (lawsb) (RecordDatum.oid (lawsb) _))
    rw [RecordDatum.wordRd_oid, passAlong_id, RecordDatum.wcable_one_single]
  · exact key (X.bendWire_obimod R' E (X.obimod_fusedWireIso E (RLaws)))
      (tw (X.bendWire_otwist_fusedWireIso R' E) (X.bendWirePass_fused0 R' E UL))
  · exact key (X.bendWire_obimod R' E (X.obimod_fusedSourceIso R' E (RLaws) hper h₁ h₂ hUL))
      (tw (X.bendWire_otwist_fusedSourceIso R' E UL) (X.bendWirePass_fused1 R' E UL))

end Bridges

/-! ### The passages of the tests, for new codes with their bridges -/

section Bridges

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

set_option hygiene false in
local notation "NB" => TestNaturals.ofBridges Y Dt L R' X E Xr hbr

/-- **The realized transport of the passage of the square of the probe, cut by `P_DD`, is natural for the passages of
the extra words**, from B2 and the bridges of the new codes. -/
theorem cellNatural_testPass (hbr : ∀ t, RealizedBridge Y (Xr t)) (b c : Bool) :
    CellNatural Y (openedNewCodes Dt L) R' X E (Y.testPassMap b c) :=
  Y.cellNatural_testPassN Dt L R' X E (NB) b c

/-- **The passage of the realized test through a letter of the wire is an opened bimodule map.** -/
theorem obimod_testWirePass (hbr : ∀ t, RealizedBridge Y (Xr t)) (b c : Bool) :
    (Rn).OBimod (RLaws) (Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b c) :=
  Y.obimod_testWirePassN Dt L R' X E hK hO (NB) b c

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "PR" => Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO

set_option hygiene false in
local notation "TP" => Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL

variable (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

include hper h₁ h₂ hUL hbr in
/-- **The passages of the realized test through all letters of the bent datum are bimodule maps.** -/
theorem obimod_testLetterPass₀ (b : Bool) (c : Fin (Rn).letters) : (Rb).OBimod (lawsb) ((TP) b c) :=
  Y.obimod_testLetterPass₀N Dt L R' X E hK hO UL hper h₁ h₂ hUL (NB) b c

include hper h₁ h₂ hU hUL hbr in
/-- **The laws of the passages of the realized test through every letter of the bent datum**: cut by the test on both
sides, unitary on the ranges. -/
theorem testLetterPass₀_laws (b : Bool) (c : Fin (Rn).letters) :
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b))
        (RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]))) =
      (TP) b c ∧
    RecordDatum.ocomp (lawsb) (RecordDatum.oadj (lawsb) ((TP) b c)) ((TP) b c) =
      RecordDatum.otensor (lawsb) ((PR) b) (RecordDatum.oid (lawsb) [c]) ∧
    RecordDatum.ocomp (lawsb) ((TP) b c) (RecordDatum.oadj (lawsb) ((TP) b c)) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((PR) b) :=
  Y.testLetterPass₀_lawsN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL (NB) b c

include hper h₁ h₂ hU hUL in
/-- **The passages of the tests of the cuts through the letters** (clause (T0)): at the position of a test the slot
twist of the passages of the realized test of its side. -/
def testLetters (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.TestLetters (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) :=
  Y.testLettersN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL (NB) O

/-- **The strand of the tests of the cuts through the record words** (clause (T0)): the cable of the passages of the
tests through the letters. -/
def testStrand (O : RecordDatum.SlotOrbit (Rb)) :
    Paper.Section15Steps.TestStrand (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O) :=
  (Y.testLetters Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).strand

include hper h₁ h₂ hU hUL hbr in
/-- **The cable of the passages of the realized test passes the cup of every letter** (clause (T0) and Lemma 15.17), at
the datum with the wire. -/
theorem testLetterPass₀_cup (b : Bool) (c : Fin (Rn).letters) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) ((PR) b) ((TP) b) [c, (Rn).dual c])
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y (openedNewCodes Dt L) R' X E
          (Y.twoLetterWord b))) (RecordDatum.ocup (RLaws) c)) =
      RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) c) ((PR) b)) :=
  Y.testLetterPass₀_cupN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL (NB) b c

include hper h₁ h₂ hU hUL in
/-- **The strand of the tests of the cuts passes the cup of every letter** (clause (T0), eq. (15.cuppass)). -/
theorem testStrand_nat_ocup (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool) (c : Fin (Rb).letters) :
    (Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).Nat i (RecordDatum.ocup (lawsb) c) :=
  Y.testStrand_nat_ocupN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL (NB) O i c

set_option hygiene false in
local notation "fw" => RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)

include hper h₁ h₂ hU hUL in
/-- **The passages of the tests through the fused letters are the transports of those through their words of wire
letters** (Lemma 15.17), for the readings of the letters on words of wire letters at the bent datum. -/
theorem testLetters_fusedPasses (O : RecordDatum.SlotOrbit (Rb)) (Xv : RecordDatum.RecordVacua (lawsb))
    (h2 : ∀ v, Xv.pass v (fw (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Xv.pass v (fw (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL)) :
    (Y.testLetters Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).FusedPasses
      (X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3) :=
  Y.testLetters_fusedPassesN Dt L R' X E hK hO UL hper h₁ h₂ hU hUL (NB) O Xv h2 h3

end Bridges

end RNatCell

end SymPlGH.Evaluation.Odd.Record
