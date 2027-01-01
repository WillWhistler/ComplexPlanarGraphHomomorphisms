module

public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed
public import SymPlGH.Evaluation.Symmetric.OpenedFixedVanish

/-!
# The twist is trivial on neutral objects in the plain case

See Lemmas 17.16 and 17.19 (`theta_N` is the parity of
`N`). Let the structural pointed palette of the completed second opening have only the
unit as a neutral label, and let the inclusion into the second opening be faithful. On a neutral object `X` with
`θ_X² = 1`, the image `W` of `(1 - θ_X) / 2` in the completed second opening is resolved by the labels. A neutral
label is the unit, and the arrows from the unit into `W` vanish, since `θ` fixes the even sectors
(`comp_source_half_eq_zero`); the arrows from `W` into a label of another grade vanish by the grade projectors. So
`W` is zero, and by faithfulness `θ_X = 1` (`twist_eq_id_of_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v uP vP w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)
  (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))

local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T
local notation "sectorEven" => GradeProjectors.evenCenter_even D T


variable {D T monodromy} (S : SymmetryInput D T monodromy)

local notation "O" => Opened (centralImage (J)) S.fib
local notation "inc" => inclusion (centralImage (J)) S.fib
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance plainTwistInst1 : MonoidalCategory O := monoidalOpened (J) S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance plainTwistInst2 : MonoidalPreadditive O := monoidal_opened_preadditive (J) S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance plainTwistInst3 : MonoidalLinear ℂ O := monoidal_opened_linear (J) S.fib
/-- `O` is left rigid: every object has a left dual. -/
local instance plainTwistInst4 : LeftRigidCategory O := openedLeftRigid (J) S.fib
/-- The braiding on `O`. -/
local instance plainTwistInst5 : BraidedCategory O :=
  braidedOpenedOfNeutral (J) S.fib T sectorNeutral (D.evenCenter_passage T)
/-- The monoidal structure on `K`. -/
local instance plainTwistInst6 : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance plainTwistInst7 : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance plainTwistInst8 : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance plainTwistInst9 : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance plainTwistInst10 : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance plainTwistInst11 : BraidedCategory K := IdempotentCompletion.braided


/-- **The twist is trivial on a neutral object in the plain case** (Lemmas 17.19 and 17.16): when the unit is the only
neutral label of the completed second opening and its inclusion is faithful, a neutral object on which the twist
squares to the identity has trivial twist. -/
theorem twist_eq_id_of_plain (hS : StructuralPointedPalette S)
    (plain : ∀ a : InvertibleLabel K, (GradeProjectors.toStructuralGrading
      (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).labelGrade
        (openedKaroubiUnit_scalarSimple (J) S.fib) a = 1 → a = 1)
    (faithful : (inc).Faithful) {X : C} (hX : D.Homogeneous X 1) (hsq : T.twist.app X ≫ T.twist.app X = 𝟙 X) :
    T.twist.app X = 𝟙 X := by
  let t : X ⟶ X := T.twist.app X
  let p : X ⟶ X := (2 : ℂ)⁻¹ • (𝟙 X - t)
  have h2 : (𝟙 X - t) ≫ (𝟙 X - t) = (2 : ℂ) • (𝟙 X - t) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.id_comp, show t ≫ t = 𝟙 X from hsq, two_smul]
    abel
  have hp : p ≫ p = p := by
    change ((2 : ℂ)⁻¹ • (𝟙 X - t)) ≫ ((2 : ℂ)⁻¹ • (𝟙 X - t)) = (2 : ℂ)⁻¹ • (𝟙 X - t)
    rw [Linear.smul_comp, Linear.comp_smul, h2, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    norm_num
  let W : K := ⟨X, (inc).map p, ((inc).map_comp p p).symm.trans (congrArg (inc).map hp)⟩
  have hI : ∀ A : D.Even T, T.twist.app ((centralImage (J)).obj A ⊗ 𝟙_ C) = 𝟙 _ := fun A => by
    have h := T.twist.naturality (ρ_ ((centralImage (J)).obj A)).hom
    simp only [Functor.id_map, Functor.id_obj] at h
    rw [show T.twist.app ((centralImage (J)).obj A) = 𝟙 _ from A.2.2] at h
    rw [← cancel_mono (ρ_ ((centralImage (J)).obj A)).hom, Category.id_comp]
    exact h.symm.trans (Category.comp_id _)
  have hW1 : (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)).Homogeneous W 1 := by
    rw [GradeProjectors.karoubi_homogeneous_iff]
    change comp ((inc).map p) (source ((D.projection 1).app X)) = (inc).map p
    rw [show (D.projection 1).app X = 𝟙 X from hX]
    exact Category.comp_id ((inc).map p)
  have hU : ∀ g : (IdempotentCompletion.liftFunctor (𝟭 O)).obj (𝟙_ K) ⟶ W, g = 0 := fun g => by
    apply Karoubi.hom_ext
    have hc : g.f ≫ W.p = g.f := Karoubi.comp_p g
    rw [← hc]
    exact comp_source_half_eq_zero T.twist hI g.f
  obtain ⟨n, j, pr, e, total⟩ := hS.2.2.2.2.2 W
  have hzero : ∀ k, pr k ≫ e k = 0 := fun k => by
    by_cases hg : (GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).labelGrade
          (openedKaroubiUnit_scalarSimple (J) S.fib) (j k) = 1
    · let φ : (IdempotentCompletion.liftFunctor (𝟭 O)).obj (j k).obj ≅
          (IdempotentCompletion.liftFunctor (𝟭 O)).obj (𝟙_ K) :=
        (IdempotentCompletion.liftFunctor (𝟭 O)).mapIso
          (eqToIso (congrArg InvertibleLabel.obj (plain _ hg)) ≪≫ InvertibleLabel.unitIso)
      have he : e k = φ.hom ≫ (φ.inv ≫ e k) := by rw [φ.hom_inv_id_assoc]
      rw [he, hU (φ.inv ≫ e k), Limits.comp_zero, Limits.comp_zero]
    · have hL := (GradeProjectors.toStructuralGrading
          (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).labelGrade_eq_iff
          (openedKaroubiUnit_scalarSimple (J) S.fib) (j k) |>.mp rfl
      have h0 := (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)).other_zero
        (X := (IdempotentCompletion.liftFunctor (𝟭 O)).obj (j k).obj) hL (Ne.symm hg)
      have hn := ((GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral)).projection 1).naturality
        (pr k)
      simp only [Functor.id_map, Functor.id_obj] at hn
      rw [h0, Limits.comp_zero, show ((GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D
        sectorNeutral)).projection 1).app W = 𝟙 W from hW1, Category.id_comp] at hn
      rw [← hn, Limits.zero_comp]
  have hW : 𝟙 W = 0 := by
    rw [← total]
    exact Finset.sum_eq_zero fun k _ => hzero k
  have hp0 : (inc).map p = (inc).map 0 := (congrArg Karoubi.Hom.f hW).trans ((inc).map_zero X X).symm
  have hp1 : p = 0 := (inc).map_injective hp0
  have h3 : 𝟙 X - t = 0 := by
    have h4 := congrArg (fun f : X ⟶ X => (2 : ℂ) • f) hp1
    simp only [p, smul_smul, smul_zero] at h4
    rwa [show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul] at h4
  exact (sub_eq_zero.mp h3).symm

end SymPlGH.Evaluation.Symmetric
