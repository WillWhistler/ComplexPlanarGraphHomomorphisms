module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress

/-!
# The symmetry of one pair of lifts, and the state of a lift through its own passages (Section 44)

Lemma 15.16, for one pair of lifts at a time, and Lemma 15.16 (the
tensor of units of `Pⁿ` and the state of a lift are passed by the passages of the probe and of the lift).

* `powerCable_unitFlip`: **the tensor of units of `Pⁿ` flips through the passage of `Pⁿ` through a word** when the unit
  of the probe flips through the passage of the probe;
* `TotalZeroLift.state_flip`: **the state of a lift flips through the passages of the lift**, its compressed tensor of
  units;
* `inverse_letters_transparent`: the inverse of the passage of a lift through a realized letter passes the state of the
  lift literally;
* `liftCross_pair_of_powers`: **(Section 44) for one pair of lifts** `x`, `y` from the equality of
  the two compressions of
  the passages of the power of the probe of `x` (`liftSymm_of_powers` for one pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section PowerCable

variable {D : ChainData d act}

/-- **The tensor of units of `Pⁿ` flips through the passage of `Pⁿ` through a word** when the unit of the probe flips
through the passage of the probe. -/
theorem powerCable_unitFlip (s : D.ProbeSide) {T : List Bool}
    (hu : ObjNatural (Passage.ofUnit (D.wordObj T)) (D.cablePassage s.letterPassage T) s.probe.unit) :
    ∀ n, ObjNatural (Passage.ofUnit (D.wordObj T)) (TotalZeroLift.powerCable s n T) (s.unitPow n)
  | 0 => (ObjNatural.id _).congr rfl (TotalZeroLift.powerCable_zero_map s T).symm
  | n + 1 => ((ObjNatural.leftUnitor_inv (Passage.ofUnit (D.wordObj T))).comp
      (ObjNatural.tensor hu (powerCable_unitFlip s hu n))).congr rfl (TotalZeroLift.powerCable_succ_map s n T).symm

/-- **The state of a lift flips through the passages of the lift** (Section 15): the tensor of units of `Pⁿ`
compressed to the lift passes through the passage of the lift through every word as through the unit. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.TotalZeroLift.state_flip {s : D.ProbeSide} (X : TotalZeroLift s)
    (hs : SideLaws s) (T : List Bool) :
    ObjNatural (Passage.ofUnit (D.wordObj T)) (X.wordPassage T) (s.unitPow X.n ≫ d.adjoint X.incl) :=
  (powerCable_unitFlip s ((unitFlip_iff s.probe _).mp (word_unit hs T)) X.n).comp
    ((ObjNatural.compress (TotalZeroLift.powerCable s X.n T) X.incl X.incl_iso (X.proj_comm_powerCable T)).congr rfl
      (X.liftWord_map T).symm)

end PowerCable

section Pairs

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The inverse of the passage of a lift through a realized letter passes the state of the lift literally**
(Section 15): the state of the lift flips through the passages of the lift (`TotalZeroLift.state_flip`). -/
theorem inverse_letters_transparent (y : Ξ) (l : Bool ⊕ (Pk ⊕ Ξ)) :
    (Passage.inverse ((liftFamily real ru X hru fix hut law).letters y l)).Transparent (lstate X (.inr (.inr y))) :=
  transparent_inverse_of_objNatural _ _
    (DetectorFamily.objNatural_letter_unit (liftFamily real ru X hru fix hut law) y l
      ((X y).state_flip (ChainData.FamilyLaws.laws (D := D) (S := S) (side y)) (lword real X l)))

/-- **(Section 15) for one pair of lifts**: if the passage of the power of the probe of `x` through the realized `y` and
the inverse of the passage of `y` through the realized power of the probe of `x` have equal compressions by the
inclusion of `x`, then `c_(y,x) c_(x,y) = 1`. -/
theorem liftCross_pair_of_powers (x y : Ξ)
    (h : ((X x).incl ▷ (X y).range) ≫ powerCross real X (side x) (X x).n y ≫
        ((X y).range ◁ d.adjoint (X x).incl) =
      ((X x).incl ▷ (X y).range) ≫ powerInverse real ru X hru fix hut law y (side x) (X x).n ≫
        ((X y).range ◁ d.adjoint (X x).incl)) :
    liftCross real X x y ≫ liftCross real X y x = 𝟙 _ := by
  rw [(liftCross_eq_power real X x y).trans (h.trans (liftCross_adjoint_power real ru X hru fix hut law x y).symm)]
  exact ((liftFamily real ru X hru fix hut law).letters y (.inr (.inr x))).unitary_right

end Pairs

end SymPlGH.Evaluation.Odd.Detectors.Alpha
