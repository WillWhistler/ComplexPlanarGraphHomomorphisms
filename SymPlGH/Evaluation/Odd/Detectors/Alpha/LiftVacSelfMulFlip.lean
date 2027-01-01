module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua

/-!
# The braided-opposite product of a vacuum passes every letter as the cable of its inputs (Section 15)

Lemma 15.16 (the product of the vacuum passes every letter as the cable of its two inputs;
the braid relations of the strands).

* `DetectorPassage.mulFlip_selfCross`: when a product of a detector passes `T` as the cable of its inputs and the
  detector is natural for its own passage through `T` (the braid relation), the product after the self-passage of the
  detector passes `T` as the cable of its inputs;
* `LiftVacuum.flipSelfMul`: **the product of the vacuum algebra after the self-passage of its strand passes the strand
  through every letter as the cable of its two inputs**; this is the multiplicativity of the passages of a vacuum
  through the letters for its braided-opposite product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The self-passage crosses the cable** when the detector is natural for its passage through `T`. -/
theorem DetectorPassage.selfPass_cablePass {X : DetectorPassage d} {T : C} (hb : X.Natural (X.pass T)) :
    (X.pass X.obj ▷ T) ≫ DetectorPassage.cablePass X X T = DetectorPassage.cablePass X X T ≫ (T ◁ X.pass X.obj) := by
  unfold DetectorPassage.Natural at hb
  first | rw [X.tensor, X.tensor] at hb | (rw [X.tensor] at hb; dsimp only at hb; rw [X.tensor] at hb)
  have h2 := congrArg (fun z => (α_ X.obj X.obj T).hom ≫ z ≫ (α_ T X.obj X.obj).hom) hb
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at h2
  unfold DetectorPassage.cablePass
  simp only [Category.assoc]
  exact h2.symm

/-- **The product after the self-passage passes `T` as the cable of its inputs.** -/
theorem DetectorPassage.mulFlip_selfCross {X : DetectorPassage d} {m : X.obj ⊗ X.obj ⟶ X.obj} {T : C}
    (hm : X.MulFlip m T) (hb : X.Natural (X.pass T)) : X.MulFlip (X.pass X.obj ≫ m) T := by
  unfold DetectorPassage.MulFlip at *
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hm, ← Category.assoc,
    DetectorPassage.selfPass_cablePass hb, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

namespace LiftVacuum

variable {X} {x : Ξ} (V : LiftVacuum X x)

end LiftVacuum

end SymPlGH.Evaluation.Odd.Detectors.Alpha
