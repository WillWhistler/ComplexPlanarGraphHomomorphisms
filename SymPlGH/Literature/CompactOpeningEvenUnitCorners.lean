module

public import SymPlGH.Literature.CompactOpeningEvenProjector
public import SymPlGH.Literature.CompactOpeningStructuralCoend
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided
public import SymPlGH.Literature.CompactOpeningStructuralUnit
public import Mathlib.CategoryTheory.Retract

/-!
# Unit copies of the even corners of the structural opening

An even neutral Karoubi object factors through the original positive
neutral projector. Split this projector in the source, and use the
actual fibre-unit resolution of the resulting even sector object.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe uS vS uC vC w

section Retract

variable {C : Type uC} [Category.{vC} C]

/-- Absorption of a split projector gives the indicated factorization of a corner. -/
def karoubiRetractOfAbsorption (Q : Karoubi C) {Y : C} (i : Y ⟶ Q.X) (r : Q.X ⟶ Y)
    (absorb : Q.p ≫ r ≫ i = Q.p) : Retract Q ((toKaroubi C).obj Y) where
  i := Q.decompId_i ≫ (toKaroubi C).map r
  r := (toKaroubi C).map i ≫ Q.decompId_p
  retract := by
    apply Karoubi.hom_ext
    change (Q.p ≫ r) ≫ i ≫ Q.p = Q.p
    calc
      _ = (Q.p ≫ r ≫ i) ≫ Q.p := by simp only [Category.assoc]
      _ = _ := by rw [absorb, Q.idem]

end Retract

section Corners

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.Braided]

local notation "IC" => centralImage J
local notation "O" => Opened IC F
local notation "inc" => inclusion IC F
local notation "K" => Karoubi O
local notation "lift" => (inc) ⋙ toKaroubi O

/-- The monoidal structure on `O`. -/
local instance evenCornerOpenedMonoidal : MonoidalCategory O := monoidalOpened J F
/-- The monoidal structure on `K`. -/
local instance evenCornerKaroubiMonoidal : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance evenCornerKaroubiLinear : Linear ℂ K := karoubiLinear ℂ

variable {Γ : Type w} [Group Γ] [Fintype Γ] {G : StructuralGrading C Γ}

omit [BraidedCategory C] [LeftRigidCategory C] [IsIdempotentComplete C] in
/-- The opened neutral corner absorbs the original neutral projector. -/
theorem GradeProjectors.openedCorner_absorbs_neutral (D : GradeProjectors C Γ)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1) (Q : K)
    (hQ : (D.opened J F sectorNeutral).karoubi.Homogeneous Q 1) :
    Q.p ≫ (inc).map ((D.projection 1).app (show C from Q.X)) = Q.p :=
  ((D.opened J F sectorNeutral).karoubi_homogeneous_iff Q 1).mp hQ

/-- Source involutivity on neutral objects gives an involutive twist on
all neutral corners of the algebraic opening. -/
theorem openedKaroubi_twistSquare (T : G.Balanced) (D : GradeProjectors C Γ)
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1)
    (sectorEven : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (Q : K) (hQ : (D.opened J F sectorNeutral).karoubi.Homogeneous Q 1) :
    (karoubiNaturalEnd (openedBalancedTwist J F T neutral sectorEven)).app Q ≫
      (karoubiNaturalEnd (openedBalancedTwist J F T neutral sectorEven)).app Q = 𝟙 Q := by
  let X : C := Q.X
  let t : Q.X ⟶ Q.X := (inc).map (T.twist.app X)
  let p : Q.X ⟶ Q.X := (inc).map ((D.projection 1).app X)
  let u : Q ⟶ Q := (karoubiNaturalEnd (openedBalancedTwist J F T neutral sectorEven)).app Q
  have absorb : Q.p ≫ p = Q.p := D.openedCorner_absorbs_neutral J F sectorNeutral Q hQ
  have square : p ≫ t ≫ t = p := by
    change (inc).map ((D.projection 1).app X) ≫ (inc).map (T.twist.app X) ≫ (inc).map (T.twist.app X) =
      (inc).map ((D.projection 1).app X)
    rw [← (inc).map_comp, ← (inc).map_comp, D.neutralProjector_twistSquare T.twist sourceSquare]
  apply Karoubi.hom_ext
  change (u ≫ u).f = Q.p
  calc
    _ = (Q.p ≫ t) ≫ t := comp_karoubiNaturalEnd_app_f (openedBalancedTwist J F T neutral sectorEven) u
    _ = (Q.p ≫ p) ≫ t ≫ t := by rw [absorb, Category.assoc]
    _ = _ := by rw [Category.assoc (Q.p), square, absorb]

/-- The chosen factorization of an even neutral corner through the
actual split of its original even projector. -/
def openedEvenCornerRetract (T : G.Balanced) (D : GradeProjectors C Γ)
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1)
    (sectorEven : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (Q : K) (hQ : (D.opened J F sectorNeutral).karoubi.Homogeneous Q 1)
    (hEven : (karoubiNaturalEnd (openedBalancedTwist J F T neutral sectorEven)).app Q = 𝟙 Q) :
    Retract Q ((lift).obj (D.evenProjectionSplit T.twist sourceSquare (show C from Q.X)).obj) := by
  let X : C := Q.X
  let split := D.evenProjectionSplit T.twist sourceSquare X
  let p : Q.X ⟶ Q.X := (inc).map ((D.projection 1).app X)
  let t : Q.X ⟶ Q.X := (inc).map (T.twist.app X)
  have absorbP : Q.p ≫ p = Q.p := D.openedCorner_absorbs_neutral J F sectorNeutral Q hQ
  have absorbT : Q.p ≫ t = Q.p := congrArg Karoubi.Hom.f hEven
  have read : (inc).map (D.evenProjection T.twist X) = (2 : ℂ)⁻¹ • (p + p ≫ t) := by
    simp only [GradeProjectors.evenProjection, Functor.map_smul, Functor.map_add, Functor.map_comp]
    rfl
  have fixed : Q.p ≫ (inc).map (D.evenProjection T.twist X) = Q.p := calc
    _ = Q.p ≫ ((2 : ℂ)⁻¹ • (p + p ≫ t)) := congrArg (fun f : Q.X ⟶ Q.X => Q.p ≫ f) read
    _ = _ := by
      rw [Linear.comp_smul, Preadditive.comp_add, ← Category.assoc,
        absorbP, absorbT, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have splitMap : (inc).map split.out ≫ (inc).map split.into = (inc).map (D.evenProjection T.twist X) :=
    ((inc).map_comp split.out split.into).symm.trans (congrArg ((inc).map) split.read)
  exact karoubiRetractOfAbsorption Q ((inc).map split.into) ((inc).map split.out)
    ((congrArg (fun f : Q.X ⟶ Q.X => Q.p ≫ f) splitMap).trans fixed)

omit [BraidedCategory C] [LeftRigidCategory C] [IsIdempotentComplete C] in
/-- Scalar simplicity of the actual structural unit survives idempotent completion. -/
theorem openedKaroubiUnit_scalarSimple [Preadditive S] [Linear ℂ S] [F.Additive] [F.Linear ℂ]
    [(IC).Full] [(IC).Faithful] [(IC).Additive] [(IC).Linear ℂ] : ScalarSimple (𝟙_ K) := by
  have scalar : ScalarSimple (𝟙_ O) := openedUnit_scalarSimple (J := J) (F := F)
  refine ⟨fun zero => scalar.id_ne_zero (congrArg Karoubi.Hom.f zero), fun f => ?_⟩
  obtain ⟨z, eq⟩ := scalar.scalar f.f
  exact ⟨z, Karoubi.hom_ext _ _ eq⟩

/-- All even neutral corners are actual finite sums of the opened unit. -/
theorem openedKaroubi_even_unitCopies [RightRigidCategory S]
    [Preadditive S] [Linear ℂ S] [F.Additive] [F.Linear ℂ]
    [(IC).Full] [(IC).Faithful] [(IC).Additive] [(IC).Linear ℂ]
    (T : G.Balanced) (D : GradeProjectors C Γ)
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1)
    (sectorEven : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (sectorCover : ∀ X, D.Homogeneous X 1 → T.twist.app X = 𝟙 X → ∃ A : S, Nonempty ((IC).obj A ≅ X))
    {d : S → ℕ} (B : ∀ A, Module.Basis (Fin (d A)) ℂ (F.obj A))
    (semisimple : StructuralGrading.Semisimple (C := K)) (Q : K)
    (hQ : (D.opened J F sectorNeutral).karoubi.Homogeneous Q 1)
    (hEven : (karoubiNaturalEnd (openedBalancedTwist J F T neutral sectorEven)).app Q = 𝟙 Q) :
    ∃ n, Nonempty (UnitCopies Q n) := by
  let split := D.evenProjectionSplit T.twist sourceSquare (show C from Q.X)
  let retract : Retract Q ((lift).obj split.obj) :=
    openedEvenCornerRetract J F T D neutral sectorNeutral sectorEven sourceSquare Q hQ hEven
  obtain ⟨A, ⟨compare⟩⟩ := sectorCover split.obj split.neutral split.even
  let fibres : UnitCopies ((inc).obj ((IC).obj A)) (d A) := unitCopiesOfFibreBasis J F B A
  let copies : UnitCopies ((lift).obj ((IC).obj A)) (d A) :=
    fibres.map (toKaroubi O) (Iso.refl (𝟙_ K))
  exact (copies.ofIso ((lift).mapIso compare)).ofRetract (openedKaroubiUnit_scalarSimple J F)
    semisimple retract.i retract.r retract.retract

end Corners
end SymPlGH.CompactOpening
