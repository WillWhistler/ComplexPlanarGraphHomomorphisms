module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass
public import SymPlGH.Evaluation.Odd.Chains.PositionCommute
public import SymPlGH.Evaluation.Odd.Fine.CornerCutSquare
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# The lifts pass the cup of the wires and commute with the positions (Sections 44 and 15)

Section 44 (the cups of `W` and the seed are intertwined by the genuine mates and the
literal passage of the seed, Section 15. The position cuts are intertwined by Section 15) and Section 15.

* `cupPasses_iff`: the genuine mate condition `CupPasses` is the literal passage of the cup by the cabled
  passage through `Wᵛ W`.
* `cup_transparent_side`, `cup_transparent_power`, `cup_cable_transparent`, `lift_cup_transparent`:
  the probes, their powers and the lifts pass the cup literally, through the word `Wᵛ W`.
* `unitCommutes_power`, `liftRange_unitCommutes`: a scalar commuting with a probe commutes with its powers and
  with the range of every lift; the positions commute with the lift ranges (`lift_position_unitCommutes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- A passage through `Z` relates to its cable with the passage through the unit by the right unitor. -/
theorem relates_unit_right {X Z : C} (q : Passage d X Z) :
    q.Relates (q.cable (Passage.throughUnit X)) (ρ_ Z).inv := by
  unfold Passage.Relates
  simp only [Passage.cable, Passage.throughUnit]
  monoidal

/-- **The genuine mate condition is the literal passage of the cup** by the cabled passage through `Wᵛ W`. -/
theorem cupPasses_iff {D W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (r : Passage d D W) (rd : Passage d D Wd) :
    CupPasses cup r rd ↔ (rd.cable r).Transparent cup := by
  unfold CupPasses Passage.Transparent Passage.cable
  exact Iff.rfl

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- The probes pass the cup of the wires literally (the genuine mates, Section 15). -/
theorem cup_transparent_side (a : Pk) :
    (((S a).letterPassage true).cable ((S a).letterPassage false)).Transparent D.cup :=
  (cupPasses_iff _ _ _).1 (ChainData.FamilyLaws.mate a)

/-- **The powers of a probe pass the cup literally.** -/
theorem cup_transparent_power (a : Pk) :
    ∀ n, (((S a).powerPassage true n).cable ((S a).powerPassage false n)).Transparent D.cup
  | 0 => by
    have h : (((Passage.ofUnit (d := d) (D.letter true)).cable (Passage.ofUnit (D.letter false)))).map =
        (Passage.ofUnit (d := d) (D.letter true ⊗ D.letter false)).map := Passage.cable_ofUnit_map
    exact Passage.transparent_congr h.symm (transparent_ofUnit _)
  | n + 1 => by
    have h := Passage.cable_tensorLeft_map ((S a).letterPassage true) ((S a).powerPassage true n)
      ((S a).letterPassage false) ((S a).powerPassage false n)
    exact Passage.transparent_congr h.symm
      (transparent_tensorLeft _ _ _ (cup_transparent_side a) (cup_transparent_power a n))

/-- The cup of the wires as a state of the word `Wᵛ W`. -/
def wireCupWord (D : ChainData d act) : 𝟙_ C ⟶ D.wordObj [true, false] := D.cup ≫ D.Wd ◁ (ρ_ D.W).inv

/-- **The cabled passage of a probe through `Wᵛ W` passes the cup literally.** -/
theorem cup_cable_transparent (a : Pk) :
    (D.cablePassage (S a).letterPassage [true, false]).Transparent (wireCupWord D) :=
  (Passage.relates_cable_right ((S a).letterPassage true)
    (relates_unit_right ((S a).letterPassage false))).transparent (cup_transparent_side a)

/-- **The lifts pass the cup literally** through the word `Wᵛ W` (Lemma 15.16 with the genuine mates). -/
theorem lift_cup_transparent {s : Pk} (X : TotalZeroLift (S s)) :
    (X.wordPassage [true, false]).Transparent (wireCupWord D) :=
  X.lift_transparent (cup_cable_transparent s)

/-! ### Positions -/

/-- Every unit endomorphism commutes with the unit object. -/
theorem unitCommutes_unit (z : 𝟙_ C ⟶ 𝟙_ C) : UnitCommutes z (𝟙_ C) :=
  (SymPlGH.Decision.Spaces.Pair.lact_unit z).trans (SymPlGH.Decision.Spaces.Pair.ract_unit z).symm

/-- A scalar commuting with a probe commutes with its powers. -/
theorem unitCommutes_power {z : 𝟙_ C ⟶ 𝟙_ C} (s : D.ProbeSide) (h : UnitCommutes z s.probe.obj) :
    ∀ n, UnitCommutes z (s.power n)
  | 0 => unitCommutes_unit z
  | n + 1 => SymPlGH.Evaluation.Odd.Fine.unitCommutes_tensor h (unitCommutes_power s h n)

/-- **A scalar commuting with a probe commutes with the range of every lift of it.** -/
theorem liftRange_unitCommutes {z : 𝟙_ C ⟶ 𝟙_ C} {s : D.ProbeSide} (X : TotalZeroLift s)
    (h : UnitCommutes z s.probe.obj) : UnitCommutes z X.range :=
  unitCommutes_of_split X.incl X.incl_iso (unitCommutes_power s h X.n)

/-- **The positions commute with the lift ranges** (Section 15). -/
theorem lift_position_unitCommutes {s : Pk} (X : TotalZeroLift (S s)) (i : Fin D.hL)
    (j : Fin D.hR) : UnitCommutes (D.zL i ≫ D.zR j) X.range :=
  liftRange_unitCommutes X (unitCommutes_comp ((side_positions s).1 i) ((side_positions s).2 j))

end SymPlGH.Evaluation.Odd.Detectors.Alpha
