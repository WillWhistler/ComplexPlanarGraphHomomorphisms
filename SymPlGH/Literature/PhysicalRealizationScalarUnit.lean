module

public import SymPlGH.Literature.PhysicalPairCompression
public import SymPlGH.Tensor.Category.Basic

/-!
# The scalar unit of a faithful monoidal realization

A faithful linear monoidal realization reads the unit as the scalar line, so the endomorphisms
of the unit are scalars.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory CategoryTheory.Category MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section ScalarUnit

variable [Preadditive C] [Linear ℂ C]
variable (H : C ⥤ ModuleCat.{0} ℂ) [H.Monoidal] [H.Faithful] [H.Linear ℂ]

include H in
/-- Faithful linear realization of the monoidal unit as the scalar
line identifies its endomorphisms with scalars. -/
theorem scalarUnit_of_monoidal_realization : HasScalarUnit C := by
  let basis := (Module.Basis.singleton Unit ℂ).map (Functor.Monoidal.εIso H).toLinearEquiv
  let read := physicalMapRead H basis basis
  have readScalar (t : ℂ) : read (t • 𝟙 (𝟙_ C)) = t • (1 : Matrix Unit Unit ℂ) := by
    have h := congrArg (fun M : Matrix Unit Unit ℂ => t • M) (physicalMapRead_id H basis)
    simpa only [read, physicalMapRead, Functor.map_smul, ModuleCat.hom_smul, map_smul] using h
  constructor
  · intro z w same
    have output := congrArg read same
    change read (z • 𝟙 (𝟙_ C)) = read (w • 𝟙 (𝟙_ C)) at output
    rw [readScalar, readScalar] at output
    simpa using congrArg (fun M : Matrix Unit Unit ℂ => M () ()) output
  · intro f
    refine ⟨read f () (), ?_⟩
    have eq : read (read f () () • 𝟙 (𝟙_ C)) = read f := by
      rw [readScalar]
      ext ⟨⟩ ⟨⟩
      simp
    apply H.map_injective
    exact ModuleCat.hom_ext ((LinearMap.toMatrix basis basis).injective eq)

end ScalarUnit

end SymPlGH
