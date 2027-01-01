module

public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import SymPlGH.Literature.NeutralReconstructionCoYoneda
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Hom spaces of the structural compact opening

A right-mate target of nonneutral grade contributes zero. A neutral
target contributes exactly the fibre of the range of its even projector.
This keeps the structural opening finite-dimensional even when the
larger, non-full opening has infinitely many contributing sectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w uS vS uF

namespace StructuralGrading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] {Γ : Type w} [Group Γ]
variable {S : Type uS} [Category.{vS} S] {I : S ⥤ C} {F : S ⥤ ModuleCat.{uF} ℂ}
variable (G : StructuralGrading C Γ)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The chosen right dual has inverse grade, by uniqueness of left duals. -/
theorem rightDual [BraidedCategory C] {X : C} [HasRightDual X] {g : Γ} (h : G.homogeneous X g) :
    G.homogeneous (Xᘁ) g⁻¹ := by
  let iso : Xᘁ ≅ ᘁ X := leftDualIso (BraidedCategory.exactPairing_swap X (Xᘁ)) HasLeftDual.exact
  exact G.ofIso iso (G.leftDual h)

/-- A right mate of distinct grades has no neutral coefficient. -/
theorem subsingleton_hom_of_distinct_grades {X Y : C} [HasRightDual X] {g h : Γ}
    (y : G.homogeneous Y h) (dual : G.homogeneous (Xᘁ) g⁻¹) (diff : h ≠ g)
    (neutral : ∀ A : S, G.homogeneous (I.obj A) 1)
    (separate : ∀ {A B a b}, G.homogeneous A a → G.homogeneous B b → a ≠ b → ∀ f : A ⟶ B, f = 0) :
    Subsingleton (Hom I F X Y) := by
  apply subsingleton_hom_of_rightMate_zero (D := Xᘁ)
  intro A f
  have nonneutral : (1 : Γ) ≠ h * g⁻¹ := by
    intro eq
    apply diff
    calc
      h = (h * g⁻¹) * g := by simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = g := by rw [← eq, one_mul]
  exact separate (neutral A) (G.tensor y dual) nonneutral f

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] in
private theorem even_projector_mul {Z : C} (p : Z ⟶ Z) (sq : p ≫ p = 𝟙 Z) :
    (((2 : ℂ)⁻¹ • (𝟙 Z + p)) ≫ ((2 : ℂ)⁻¹ • (𝟙 Z + p))) = (2 : ℂ)⁻¹ • (𝟙 Z + p) := by
  have sum : (𝟙 Z + p) ≫ (𝟙 Z + p) = (2 : ℂ) • (𝟙 Z + p) := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id, sq, two_smul]
    abel
  rw [Linear.smul_comp, Linear.comp_smul, sum, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] in
private theorem even_projector_comp {Z : C} (p : Z ⟶ Z) (sq : p ≫ p = 𝟙 Z) :
    ((2 : ℂ)⁻¹ • (𝟙 Z + p)) ≫ p = (2 : ℂ)⁻¹ • (𝟙 Z + p) := by
  rw [Linear.smul_comp, Preadditive.add_comp, Category.id_comp, sq, add_comm]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Splitting the even projector of a neutral target supplies its
right-mate representation in the full even sector. -/
theorem exists_even_rightMateRepresentation [IsIdempotentComplete C] {Z : C}
    (p : 𝟭 C ⟶ 𝟭 C) (neutral : G.homogeneous Z 1)
    (square : p.app Z ≫ p.app Z = 𝟙 Z)
    (sectorEven : ∀ A : S, p.app (I.obj A) = 𝟙 _)
    (liftEven : ∀ U, G.homogeneous U 1 → p.app U = 𝟙 U → ∃ A : S, Nonempty (I.obj A ≅ U)) :
    ∃ A : S, Nonempty (RightMateRepresentation I A Z) := by
  let pZ : Z ⟶ Z := p.app Z
  let P : Z ⟶ Z := (2 : ℂ)⁻¹ • (𝟙 Z + pZ)
  obtain ⟨U, i, r, split, proj⟩ := IsIdempotentComplete.idempotents_split Z P (even_projector_mul pZ square)
  have iP : i ≫ P = i := by rw [← proj, ← Category.assoc, split, Category.id_comp]
  have ip : i ≫ p.app Z = i := by
    calc
      _ = i ≫ P ≫ pZ := by rw [← Category.assoc, iP]
      _ = i := by rw [show P ≫ pZ = P from even_projector_comp pZ square, iP]
  have even : p.app U = 𝟙 U := by
    have natural := (p.naturality i).symm
    simp only [Functor.id_map, ip] at natural
    calc
      _ = ((p.app U : U ⟶ U) ≫ i) ≫ r := by
        rw [Category.assoc, split]
        exact (Category.comp_id (p.app U : U ⟶ U)).symm
      _ = 𝟙 U := by rw [natural, split]
  obtain ⟨A, ⟨iso⟩⟩ := liftEven U (G.retract i r split neutral) even
  have fixed {B : S} (f : I.obj B ⟶ Z) : f ≫ P = f := by
    have natural := p.naturality f
    simp only [Functor.id_map, sectorEven, Category.id_comp] at natural
    have fixedByTwist : f ≫ pZ = f := natural
    dsimp only [P]
    rw [Linear.comp_smul, Preadditive.comp_add, Category.comp_id, fixedByTwist, ← two_smul ℂ,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  exact ⟨A, ⟨{
    into := iso.hom ≫ i
    out := r ≫ iso.inv
    split := by simp only [Category.assoc, reassoc_of% split, Iso.hom_inv_id]
    covers := fun f => by simpa only [Category.assoc, Iso.inv_hom_id_assoc, proj] using fixed f }⟩⟩

variable [Preadditive S] [Linear ℂ S] [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ]
variable [F.Additive] [F.Linear ℂ]

/-- Between homogeneous structural objects the opened Hom space is
finite-dimensional by the neutral right-mate computation. -/
theorem finiteDimensional_hom_of_homogeneous {X Y : C} [HasRightDual X] [IsIdempotentComplete C]
    {g h : Γ} (y : G.homogeneous Y h) (dual : G.homogeneous (Xᘁ) g⁻¹)
    (p : 𝟭 C ⟶ 𝟭 C) (sector : ∀ A : S, G.homogeneous (I.obj A) 1 ∧ p.app (I.obj A) = 𝟙 _)
    (square : ∀ Z, G.homogeneous Z 1 → p.app Z ≫ p.app Z = 𝟙 Z)
    (liftEven : ∀ U, G.homogeneous U 1 → p.app U = 𝟙 U → ∃ A : S, Nonempty (I.obj A ≅ U))
    (separate : ∀ {A B a b}, G.homogeneous A a → G.homogeneous B b → a ≠ b → ∀ f : A ⟶ B, f = 0)
    (finiteFibre : ∀ A : S, FiniteDimensional ℂ (F.obj A : Type uF)) :
    FiniteDimensional ℂ (Hom I F X Y) := by
  by_cases eq : h = g
  · subst h
    have neutral : G.homogeneous (Y ⊗ Xᘁ) 1 := by simpa only [mul_inv_cancel] using G.tensor y dual
    obtain ⟨A, ⟨r⟩⟩ := G.exists_even_rightMateRepresentation p neutral (square _ neutral)
      (fun B => (sector B).2) liftEven
    let := finiteFibre A
    exact Module.Finite.of_injective (r.homEquiv : Hom I F X Y ≃ₗ[ℂ] (F.obj A : Type uF)).toLinearMap
      r.homEquiv.injective
  · let := G.subsingleton_hom_of_distinct_grades (I := I) (F := F) y dual eq (fun A => (sector A).1) separate
    infer_instance

end StructuralGrading

namespace FiniteResolution

variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]

/-- Finite-dimensional Hom spaces between the resolving objects bound
the Hom space between their finite retracts. -/
theorem finiteDimensional_hom {A B : D} {J K : Type*} {L : J → D} {M : K → D}
    (hA : FiniteResolution L A) (hB : FiniteResolution M B)
    (finite : ∀ j k, FiniteDimensional ℂ (L j ⟶ M k)) : FiniteDimensional ℂ (A ⟶ B) := by
  obtain ⟨n, j, p, e, totalA⟩ := hA
  obtain ⟨m, k, q, i, totalB⟩ := hB
  let read : (A ⟶ B) →ₗ[ℂ] (∀ a : Fin n, ∀ b : Fin m, L (j a) ⟶ M (k b)) :=
    { toFun f a b := e a ≫ f ≫ q b
      map_add' f g := by
        funext a b
        simp only [Preadditive.add_comp, Preadditive.comp_add, Pi.add_apply]
      map_smul' z f := by
        funext a b
        simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply, Pi.smul_apply] }
  have recover (f : A ⟶ B) : ∑ a, ∑ b, p a ≫ read f a b ≫ i b = f := by
    calc
      _ = (∑ a, p a ≫ e a) ≫ f ≫ (∑ b, q b ≫ i b) := by
        rw [Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro a _
        simp only [read, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, Preadditive.comp_sum]
      _ = f := by rw [totalA, totalB, Category.comp_id, Category.id_comp]
  have inj : Function.Injective read := by
    intro f g eq
    rw [← recover f, eq, recover g]
  let (a : Fin n) (b : Fin m) := finite (j a) (k b)
  exact Module.Finite.of_injective read inj

end FiniteResolution

section StructuralOpening

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [Group Γ] {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  {I : S ⥤ C} [I.Monoidal] [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]

/-- All Hom spaces of the structural opening are finite-dimensional.
This uses fullness of the even sector inside the structural category. -/
theorem StructuralGrading.finiteDimensional_opened_hom (G : StructuralGrading C Γ)
    (p : 𝟭 C ⟶ 𝟭 C) (sector : ∀ A : S, G.homogeneous (I.obj A) 1 ∧ p.app (I.obj A) = 𝟙 _)
    (square : ∀ Z, G.homogeneous Z 1 → p.app Z ≫ p.app Z = 𝟙 Z)
    (liftEven : ∀ U, G.homogeneous U 1 → p.app U = 𝟙 U → ∃ A : S, Nonempty (I.obj A ≅ U))
    (separate : ∀ {A B a b}, G.homogeneous A a → G.homogeneous B b → a ≠ b → ∀ f : A ⟶ B, f = 0)
    (finiteFibre : ∀ A : S, FiniteDimensional ℂ (F.obj A : Type)) (X Y : Opened I F) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  let inc := inclusion I F
  have finite {A B : C} (hA : ∃ g, G.homogeneous A g) (hB : ∃ h, G.homogeneous B h) :
      FiniteDimensional ℂ (inc.obj A ⟶ inc.obj B) := by
    obtain ⟨g, hg⟩ := hA
    obtain ⟨h, hh⟩ := hB
    exact G.finiteDimensional_hom_of_homogeneous hh (G.rightDual hg) p sector square liftEven separate finiteFibre
  exact (G.split (show C from X)).map inc |>.finiteDimensional_hom
    ((G.split (show C from Y)).map inc) (fun A B => finite A.property B.property)

end StructuralOpening

end SymPlGH.CompactOpening
