module

public import SymPlGH.Core.Finite.FiniteTorusRelationTests
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Pi

/-!
# Monomial coordinates on the saturated relation locus

The quotient of the integer exponent lattice by the saturated
relations embeds into a product of torsion-free groups. It is a
finite free abelian group. A basis of that quotient gives the
same integer exponent chart over every coefficient unit group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

variable {I G : Type*} [Fintype I] [CommGroup G]

/-- The integer exponent vectors that are torsion relations for every tuple in `S`. -/
def saturatedTorusLattice (S : Set (I → G)) : Submodule ℤ (I → ℤ) :=
  LinearMap.ker (LinearMap.pi (fun A : S => torsionTest A.val))

/-- An exponent vector lies in the saturated torus lattice of `S` exactly when its character has
    finite order at every point of `S`. -/
theorem mem_saturatedTorusLattice (S : Set (I → G)) (e : I → ℤ) :
    e ∈ saturatedTorusLattice S ↔ ∀ A ∈ S, IsOfFinOrder (torusCharacter e A) := by
  rw [saturatedTorusLattice, LinearMap.mem_ker, funext_iff]
  simp only [LinearMap.pi_apply, Pi.zero_apply, torsionTest_eq_zero_iff]
  exact ⟨fun h A hA => h ⟨A, hA⟩, fun h A => h A.val A.property⟩

private theorem torusExponentMap_single {H : Type*} [CommGroup H] [DecidableEq I]
    (A : I → H) (i : I) :
    torusExponentMap A (Pi.single i 1) = Additive.ofMul (A i) :=
  congrArg Additive.ofMul (torusCharacter_single A i)

/-- A saturated system of unit relations has one monomial
parametrization over any chosen commutative unit group. -/
theorem exists_monomialChart_of_saturatedTorusRelations (S : Set (I → G)) :
    ∃ (r : ℕ) (exponent : I → Fin r → ℤ),
      ∀ (H : Type*) [CommGroup H] (A : I → H),
        (∀ e : I → ℤ, e ∈ saturatedTorusLattice S → torusCharacter e A = 1) ↔
          ∃ z : Fin r → H, ∀ i, A i = ∏ j, z j ^ exponent i j := by
  classical
  let L := saturatedTorusLattice S
  let lift := LinearMap.pi (fun A : S => torsionTest A.val)
  let _ : HasUniqueDiv (Additive G ⧸ AddCommGroup.torsion (Additive G)) :=
    ⟨fun _ nz x y eq =>
      eq_of_nsmul_eq_nsmul_of_addCommute nz (show AddCommute x y from add_comm x y) eq⟩
  let into := (LinearMap.range lift).subtype.comp lift.quotKerEquivRange.toLinearMap
  let _ : Module.IsTorsionFree ℤ ((I → ℤ) ⧸ L) :=
    Function.Injective.moduleIsTorsionFree into
      (Subtype.val_injective.comp lift.quotKerEquivRange.injective) (map_smul into)
  let r := Module.finrank ℤ ((I → ℤ) ⧸ L)
  let basis : Module.Basis (Fin r) ℤ ((I → ℤ) ⧸ L) := Module.finBasis ℤ _
  let e : I → ((I → ℤ) ⧸ L) := fun i => L.mkQ (Pi.single i 1)
  let exponent (i : I) (j : Fin r) := basis.repr (e i) j
  refine ⟨r, exponent, fun H _ A => ?_⟩
  have eval (f : ((I → ℤ) ⧸ L) →ₗ[ℤ] Additive H) (i : I) :
      (f (e i)).toMul = ∏ j, (f (basis j)).toMul ^ exponent i j := by
    conv_lhs => rw [← basis.sum_repr (e i), map_sum, toMul_sum]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_zsmul]
    rfl
  constructor
  · intro relations
    have kills : L ≤ LinearMap.ker (torusExponentMap A) :=
      fun a ha => LinearMap.mem_ker.mpr (relations a ha)
    let f := L.liftQ (torusExponentMap A) kills
    refine ⟨fun j => (f (basis j)).toMul, fun i => ?_⟩
    have h := eval f i
    change (torusExponentMap A (Pi.single i 1)).toMul = _ at h
    rw [torusExponentMap_single] at h
    exact h
  · rintro ⟨z, read⟩ e' inL
    let f : ((I → ℤ) ⧸ L) →ₗ[ℤ] Additive H :=
      basis.constr ℤ (fun j => Additive.ofMul (z j))
    have compose : torusExponentMap A = f.comp L.mkQ := by
      apply (Pi.basisFun ℤ I).ext
      intro i
      simp only [Pi.basisFun_apply, torusExponentMap_single, LinearMap.comp_apply]
      apply Additive.toMul.injective
      change A i = (f (e i)).toMul
      rw [eval, read]
      apply Finset.prod_congr rfl
      intro j _
      rw [Module.Basis.constr_basis]
      rfl
    change (torusExponentMap A e').toMul = 1
    rw [compose, LinearMap.comp_apply, show L.mkQ e' = 0 from (Submodule.Quotient.mk_eq_zero L).mpr inL, map_zero]
    rfl

end SymPlGH
