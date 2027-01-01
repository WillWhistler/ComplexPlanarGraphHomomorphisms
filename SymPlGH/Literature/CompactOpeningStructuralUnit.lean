module

public import SymPlGH.Literature.CompactOpeningNeutralComparison
public import SymPlGH.Literature.CompactOpeningUnitCopies
public import SymPlGH.Literature.NeutralReconstructionCoYoneda

/-!
# The structural opened unit and its finite direct sums

The structural sector is full, so the endomorphisms of the
opened unit are just the fibre of the original unit. In the
semisimple opening, any retract of unit copies is again unit copies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v uS vS

section ScalarUnit

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] {X : D}

/-- An endomorphism space linearly equivalent to the scalar field
has the identity as a basis. -/
theorem ScalarSimple.ofLinearEquiv (read : (X ⟶ X) ≃ₗ[ℂ] ℂ) : ScalarSimple X := by
  have idLive : 𝟙 X ≠ 0 := by
    intro zero
    have vanish : read.symm 1 = 0 := by
      rw [← Category.id_comp (read.symm 1), zero, Limits.zero_comp]
    exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg read vanish)
  have readLive : read (𝟙 X) ≠ 0 := (read.map_ne_zero_iff).mpr idLive
  refine ⟨idLive, fun f => ⟨read f / read (𝟙 X), read.injective ?_⟩⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ readLive]

end ScalarUnit

section Retracts

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
variable {X Y : D} {n : ℕ}

/-- Every object with a finite resolution through the scalar unit
is a direct sum of units in the semisimple category. -/
theorem exists_unitCopies_of_unitResolution (unit : ScalarSimple (𝟙_ D))
    (semisimple : StructuralGrading.Semisimple (C := D)) (resolves : FiniteResolution (fun _ : Unit => 𝟙_ D) X) :
    ∃ m, Nonempty (UnitCopies X m) := by
  classical
  obtain ⟨m, ⟨P⟩⟩ := semisimple X
  have iso (i : Fin m) : Nonempty ((P.label i).val ≅ 𝟙_ D) := by
    obtain ⟨_, into, out, split⟩ := (P.label i).property.retract_of_resolution
      (resolves.ofRetract (P.into i) (P.out i) (P.diagonal i))
    exact ⟨(P.label i).property.isoOfRetract unit into out split⟩
  let Q := P.ofSummandIso (M := fun _ : Unit => 𝟙_ D) (fun _ => ()) (fun i => (iso i).some)
  exact ⟨m, ⟨Q.into, Q.out, Q.diagonal, Q.offDiagonal, Q.total⟩⟩

/-- A split subobject of unit copies is again a finite sum of units. -/
theorem UnitCopies.ofRetract (P : UnitCopies Y n) (unit : ScalarSimple (𝟙_ D))
    (semisimple : StructuralGrading.Semisimple (C := D)) (i : X ⟶ Y) (r : Y ⟶ X) (split : i ≫ r = 𝟙 X) :
    ∃ m, Nonempty (UnitCopies X m) :=
  exists_unitCopies_of_unitResolution unit semisimple
    ((show FiniteResolution (fun _ : Unit => 𝟙_ D) Y from ⟨n, fun _ => (), P.out, P.into, P.total⟩).ofRetract i r split)

end Retracts

section FullOpening

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S] [Linear ℂ S]
  {J : S ⥤ Center C} [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.Braided] [F.Additive] [F.Linear ℂ]
  [(centralImage J).Full] [(centralImage J).Faithful] [(centralImage J).Additive] [(centralImage J).Linear ℂ]

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance structuralUnitOpenedMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F

/-- With a full sector inside the structural category the algebraic
opened unit is scalar. -/
theorem openedUnit_scalarSimple : ScalarSimple (𝟙_ (Opened (centralImage J) F)) := by
  let e : (centralImage J).obj (𝟙_ S) ≅ (𝟙_ C) ⊗ (𝟙_ C) :=
    (Functor.Monoidal.εIso (centralImage J)).symm ≪≫ (λ_ (𝟙_ C)).symm
  let read := representedHomEquiv (F := F) (X := 𝟙_ C) e
  exact ScalarSimple.ofLinearEquiv (read.trans (Functor.Monoidal.εIso F).symm.toLinearEquiv)

end FullOpening

end SymPlGH.CompactOpening
