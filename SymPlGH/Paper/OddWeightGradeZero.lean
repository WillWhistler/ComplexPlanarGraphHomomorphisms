module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftData
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress

/-!
# Single wires and the lifts of grade zero (Section 15, Step 10, (10g) and (10k))

Named steps (10j) (W3) and (10k) (K3) to (K5) of the proof of Section 15, and (10g) on the ambient, in the
formalisation's terms.

The lifts of the single wires are the probes `S b` of a family on a chain datum, with realisations `B.real b` (a
`FamBridge`); a lift of grade zero is a `TotalZeroLift`: the range of a projection on a power `Pⁿ` of a probe that
commutes with the passages of the power, with its own passages through the words of the legs (`wordPassage`). The
lifts of grade zero act as detectors on the ambient of words over the legs, the probes and the lifts (`wdet`,
`liftXs`); a map is natural for a detector when it commutes with the passages of that detector.

* (W3): the passage of a lift of grade zero through a word of legs is the passage of the power of the probe,
  factor after factor, compressed to the lift (`gradeZeroLift_passage_restricts`); its passage through another lift
  is the compression of the passage of the power (`gradeZeroLift_cross_restricts`).
* (K3), equation (15.seedpass): a lift of grade zero passes the states of the legs (the seed of the leg and the
  dual seed) unchanged (`gradeZeroLift_seedPass`), and the realised units of the single wires
  (`gradeZeroLift_unitPass`).
* (K4), equation (15.wireyb): the passages `c_{P,Q}` of the single wires through one another commute with the
  passages of every lift of grade zero (`gradeZeroLift_wireCross_natural`, and `gradeZeroLift_wireCross_natural_amb`
  on the ambient); equation (15.wirelegyb): so do the passages of the single wires through the legs
  (`gradeZeroLift_wireLeg_natural`).
* (K5), equation (15.liftfusion): from the lifted fusion identity `s (1 ⊗ μ)(Π ⊗ 1)(1 ⊗ μ^*) = 1` (`Gram`),
  `√s (Π ⊗ 1)(1 ⊗ μ^*)` is an isometry from `P P` into the product of the lift of grade zero with `P`, natural for
  every lift of grade zero (`gradeZeroLift_fusion_isometry`).
* (10g), equation (15.diag) on the ambient: every place acts alike on the two sides of every lift of a single wire
  (`singleWireLift_place_diag_amb`), and commutes with every lift of grade zero (`place_natural_amb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-! ### (W3) The passages of a lift of grade zero are restrictions -/

/-- **(W3)**: the passage of a lift of grade zero through a word of legs is the passage of the power of its probe,
factor after factor, compressed by the inclusion of the lift. -/
theorem gradeZeroLift_passage_restricts (x : Ξ) (T : List Bool) :
    ((X x).wordPassage T).map =
      ((X x).incl ▷ D.wordObj T) ≫ (TotalZeroLift.powerCable (S (side x)) (X x).n T).map ≫
        (D.wordObj T ◁ d.adjoint (X x).incl) :=
  (X x).liftWord_map T

/-- **(W3) between two lifts of grade zero**: the passage of the lift `x` through the lift `y` is the passage of the
power of the probe of `x` through the realised `y`, compressed by the inclusion of `x`. -/
theorem gradeZeroLift_cross_restricts (x y : Ξ) :
    liftCross B.real X x y = ((X x).incl ▷ (X y).range) ≫ powerCross B.real X (side x) (X x).n y ≫
      ((X y).range ◁ d.adjoint (X x).incl) :=
  liftCross_eq_power B.real X x y

/-! ### (K3) What is passed unchanged -/

/-- **Equation (15.seedpass), (K3)**: a lift of grade zero passes the state of each leg unchanged: the seed of the
leg `W` and the dual seed of `Wᵛ`. -/
theorem gradeZeroLift_seedPass (x : Ξ) (b : Bool) :
    ((X x).wordPassage [b]).Transparent (wireState D b ≫ (ρ_ (D.letter b)).inv) :=
  (X x).lift_transparent (wireState_cable_transparent (side x) b)

include hut in
/-- **(K3), the realised units**: a lift of grade zero passes the realised unit of every single wire unchanged. -/
theorem gradeZeroLift_unitPass (x : Ξ) (b : Pk) :
    ((X x).wordPassage (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl) :=
  (X x).lift_transparent (hut (side x) b)

/-! ### (K4) The passages of the single wires are passed -/

include hru fix hut law in
/-- **Equation (15.wireyb), (K4)**: the passage `c_{P,Q}` of one single-wire lift through another commutes with the
passages of every lift of grade zero. -/
theorem gradeZeroLift_wireCross_natural (a b : Pk) (y : Ξ) :
    (wdet B.real ru X hru fix hut law y).Natural (crossW B X a b) :=
  crossW_natural B ru X hru fix hut law a b y

include hru fix hut law in
/-- **Equation (15.wireyb), (K4), on the ambient**: the passage of one single-wire lift through another is a unitary
of the ambient natural for every lift of grade zero. -/
theorem gradeZeroLift_wireCross_natural_amb (a b : Pk) (y : Ξ) :
    IsUnitary (aAmbientDagger d (lobj X)) (crossAmb B X a b) ∧
      (liftXs B.real ru X hru fix hut law y).Natural (crossAmb B X a b) :=
  ⟨crossAmb_unitary B X a b, crossAmb_natural B ru X hru fix hut law a b y⟩

/-- The passage of a single-wire lift through a leg, as a map of words. -/
def wireLegW (a : Pk) (b : Bool) :
    plW X a ⊗ (FreeMonoidalCategory.of (Sum.inl b) : AWords (lobj X)) ⟶
      (FreeMonoidalCategory.of (Sum.inl b) : AWords (lobj X)) ⊗ plW X a :=
  InducedCategory.homMk ((S a).letterPassage b).map

include hru fix hut law in
/-- **Equation (15.wirelegyb), (K4)**: the passage of a single-wire lift through a leg commutes with the passages of
every lift of grade zero. -/
theorem gradeZeroLift_wireLeg_natural (a : Pk) (b : Bool) (y : Ξ) :
    (wdet B.real ru X hru fix hut law y).Natural (wireLegW X a b) := by
  refine (liftFamily B.real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inr (Sum.inl a))) (.of (Sum.inl b)))
    (V := .tensor (.of (Sum.inl b)) (.of (Sum.inr (Sum.inl a))))
    ((S a).letterPassage b).map ?_ (DetectorFamily.realize_actual (letterPassage_actual b)) y
  have t := letterPassage_unit (ChainData.FamilyLaws.laws (S := S) a) b
  unfold Passage.UnitFlip at t
  change ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ wireState D b)) ≫ ((S a).letterPassage b).map =
    (λ_ (𝟙_ C)).inv ≫ (wireState D b ⊗ₘ (S a).probe.unit)
  calc ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ wireState D b)) ≫ ((S a).letterPassage b).map
      = wireState D b ≫ ((λ_ _).inv ≫ (S a).probe.unit ▷ _ ≫ ((S a).letterPassage b).map) := by
        rw [MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
        rw [← leftUnitor_inv_naturality_assoc]
    _ = wireState D b ≫ (ρ_ _).inv ≫ _ ◁ (S a).probe.unit := by rw [t]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

/-! ### (K5) The lifted fusion identity -/

variable (hn : ∀ x, (X x).n = 2)

include hru fix hut law in
/-- **Equation (15.liftfusion), (K5)**: given the lifted fusion identity `s (1 ⊗ μ)(Π ⊗ 1)(1 ⊗ μ^*) = 1` on `P P`
(`Gram`), for every lift `x` of grade zero on the square of its probe the map `√s (Π ⊗ 1)(1 ⊗ μ^*)` from `P P` into the
product of the lift with `P` is an isometry, natural for every lift of grade zero. -/
theorem gradeZeroLift_fusion_isometry (gram : Gram X hn) (x : Ξ) :
    ∃ s : ℝ, 0 < s ∧ jW X hn x s ≫ (AWords.dagger d (lobj X)).adjoint (jW X hn x s) = 𝟙 _ ∧
      ∀ y, (wdet B.real ru X hru fix hut law y).Natural (jW X hn x s) := by
  obtain ⟨s, hs, hg⟩ := gram x
  exact ⟨s, hs, jW_iso X hn x s hs hg, fun y => jW_natural B ru X hru fix hut law hn x s y⟩

/-! ### (10g) on the ambient -/

section Places

variable [Fintype Ξ] [LinearOrder Ξ]

/-- **Equation (15.diag) on the ambient**: every place acts alike on the two sides of every lift of a single wire. -/
theorem singleWireLift_place_diag_amb (p : Ξ) (c : Fin D.hL × Fin D.hR) :
    lact (liftPosition X c) (liftChain X p).obj = ract (liftPosition X c) (liftChain X p).obj :=
  liftChain_diag X p c

include hru fix hut law in
/-- **(10g) for the lifts of grade zero**: every place commutes with the passages of every lift of grade zero. -/
theorem place_natural_amb (c : Fin D.hL × Fin D.hR) (y : Ξ) :
    (liftXs B.real ru X hru fix hut law y).Natural (liftPosition X c) :=
  liftPosition_natural B ru X hru fix hut law c y

end Places

end SymPlGH.Paper.OddWeight
