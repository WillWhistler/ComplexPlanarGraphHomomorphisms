module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua

/-!
# The strand of a lift passes the unit of another vacuum (Lemma 15.16 and Section 15)

Lemma 15.16 (the units of the vacua pass the strands literally), Section 15.

`Detectors.Alpha.LiftVacuum.unitPair_strandPass`: for vacua `V_x`, `V_y` on the letters of two lifts with unscaled
units `u_x`, `u_y` (the unit of the probe followed by the adjoint of the inclusion of the letter), the product
`u_x ⊗ u_y` followed by the passage of the strand of `x` through the letter of `y` is `u_y ⊗ u_x`: the unit of
`V_y` is natural for the strand of `x` (`LiftVacuum.natUnit`, rescaled by the closure scale) and the strand passes
the empty word by the unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

namespace LiftVacuum

/-- **The unscaled unit of a vacuum on the letter of a lift**: the unit of the probe followed by the adjoint of the
inclusion of the letter. -/
abbrev unitWord {x : Ξ} (V : LiftVacuum X x) : 𝟙_ (AWords (lobj X)) ⟶ V.alg.obj :=
  InducedCategory.homMk ((S (side x)).probe.unit ≫ d.adjoint V.ι)

/-- **The strand of a lift passes the unit of another vacuum** (Lemma 15.16 and Section 15):
`(u_x ⊗ u_y) ≫ c = u_y ⊗ u_x`
for the passage `c` of the strand of `x` through the letter of `y`, with `u` the unscaled units of the vacua. -/
theorem unitPair_strandPass {x y : Ξ} (Vx : LiftVacuum X x) (Vy : LiftVacuum X y) :
    (λ_ (𝟙_ (AWords (lobj X)))).inv ≫
        (Vx.unitWord ⊗ₘ Vy.unitWord) ≫
        (liftStrand real ru X hru fix hut law x).pass Vy.alg.obj =
      (λ_ (𝟙_ (AWords (lobj X)))).inv ≫
        (Vy.unitWord ⊗ₘ Vx.unitWord) := by
  have hN0 := (liftFamily real ru X hru fix hut law).wordNatural_of_state (U := .unit)
    (V := .of (Sum.inr (Sum.inr y))) ((S (side y)).probe.unit ≫ d.adjoint Vy.ι)
    ((Category.id_comp _).trans Vy.unit)
    (DetectorFamily.realize_actual (A := liftAlphabet real ru X hru fix)
      (act.comp_mem (side_unit_actual (S := S) (side y)) (act.adjoint_mem Vy.actual))) x
  have hN : Vx.alg.obj ◁ Vy.unitWord ≫
        (liftStrand real ru X hru fix hut law x).pass Vy.alg.obj =
      (liftStrand real ru X hru fix hut law x).pass (𝟙_ _) ≫
        Vy.unitWord ▷ Vx.alg.obj := hN0
  have hu : ((liftStrand real ru X hru fix hut law x).pass (𝟙_ _) : Vx.alg.obj ⊗ 𝟙_ _ ⟶ 𝟙_ _ ⊗ Vx.alg.obj) =
      (ρ_ Vx.alg.obj).hom ≫ (λ_ Vx.alg.obj).inv := (liftStrand real ru X hru fix hut law x).unit
  have hc : (λ_ (𝟙_ (AWords (lobj X)))).inv ≫ (Vx.unitWord ▷ 𝟙_ _ ≫ ((ρ_ Vx.alg.obj).hom ≫
      (λ_ Vx.alg.obj).inv) ≫ (Vy.unitWord ▷ Vx.alg.obj)) =
      (λ_ (𝟙_ (AWords (lobj X)))).inv ≫ (Vy.unitWord ⊗ₘ Vx.unitWord) := by
    simp only [Category.assoc]
    rw [MonoidalCategory.rightUnitor_naturality_assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalCategory.whisker_exchange, ← MonoidalCategory.tensorHom_def, ← MonoidalCategory.unitors_equal,
      Iso.inv_hom_id_assoc]
  refine (congrArg ((λ_ (𝟙_ (AWords (lobj X)))).inv ≫ ·)
    ((congrArg (· ≫ (liftStrand real ru X hru fix hut law x).pass Vy.alg.obj)
      (MonoidalCategory.tensorHom_def Vx.unitWord Vy.unitWord)).trans
      ((Category.assoc _ _ _).trans (congrArg (Vx.unitWord ▷ 𝟙_ _ ≫ ·)
        (hN.trans (congrArg (· ≫ Vy.unitWord ▷ Vx.alg.obj) hu)))))).trans hc

end LiftVacuum

end SymPlGH.Evaluation.Odd.Detectors.Alpha
