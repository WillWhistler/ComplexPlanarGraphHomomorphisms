module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftRetract
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress

/-!
# The crossing of a lift through a lift as the passage through the power of the probe (Section 15)

Lemma 15.16 (the lift passes the words as the restriction of the power; the anchor
rule; the unit anchor; the crossings of the lifts).

For a family of lifts with the laws of the lift detectors, the inclusion of a lift `x` into the chain word `Pⁿ` of its
probe carries the state of `x` to the product state of the word, so the passages of every lift `y` are natural for it
(`liftWord_natural_of_state`). Hence the crossing of `y` through `x` is the passage of `y` through the chain word,
factor after factor through the realized probe, compressed by the inclusion (`liftCross_eq_passive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- The inclusion of a lift into the chain word of the power of its probe. -/
abbrev liftPowRead (x : Ξ) : (X x).range ⟶ aread (lobj X) (powWord (Ξ := Ξ) (side x) (X x).n) :=
  (X x).incl ≫ powRead X (side x) (X x).n

/-- The inclusion of a lift into the chain word of its power is an isometry. -/
theorem liftPowRead_iso (x : Ξ) : liftPowRead X x ≫ d.adjoint (liftPowRead X x) = 𝟙 _ := by
  rw [adjoint_comp', Category.assoc, ← Category.assoc (powRead X _ _), powRead_iso, Category.id_comp,
    (X x).incl_iso]

include fix in
/-- The inclusion of a lift into the chain word of its power carries the state of the lift to the product state. -/
theorem rstate_liftPowRead (x : Ξ) :
    (liftAlphabet real ru X hru fix).rstate (.of (.inr (.inr x))) ≫ liftPowRead X x =
      (liftAlphabet real ru X hru fix).rstate (powWord (side x) (X x).n) := by
  change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫ (X x).incl ≫ powRead X _ _ = _
  rw [rstate_powWord real ru X hru fix, ← Category.assoc, lstate_incl X fix]

include hut law in
/-- **The crossing of a lift `y` through a lift `x` is the passage of `y` through the chain word of the power of the
probe of `x`, compressed by the inclusion of `x`** (Lemma 15.16 with the unit anchor of Lemma 15.16). -/
theorem liftCross_eq_passive (y x : Ξ) :
    liftCross real X y x = ((X y).range ◁ liftPowRead X x) ≫
      (((liftFamily real ru X hru fix hut law).letters y).word (powWord (side x) (X x).n)).map ≫
      (d.adjoint (liftPowRead X x) ▷ (X y).range) := by
  have h := liftWord_natural_of_state real ru X hru fix hut law y (U := .of (.inr (.inr x)))
    (liftPowRead X x) (rstate_liftPowRead real ru X hru fix x)
    (act.comp_mem (X x).incl_actual (powRead_actual X _ _))
  change ((X y).range ◁ liftPowRead X x) ≫ _ = liftCross real X y x ≫ (liftPowRead X x ▷ (X y).range) at h
  calc liftCross real X y x =
      liftCross real X y x ≫ ((liftPowRead X x ≫ d.adjoint (liftPowRead X x)) ▷ (X y).range) := by
        rw [liftPowRead_iso, MonoidalCategory.id_whiskerRight, Category.comp_id]
    _ = (liftCross real X y x ≫ (liftPowRead X x ▷ (X y).range)) ≫ (d.adjoint (liftPowRead X x) ▷ (X y).range) := by
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = _ := by rw [← h]; exact Category.assoc _ _ _

end SymPlGH.Evaluation.Odd.Detectors.Alpha
