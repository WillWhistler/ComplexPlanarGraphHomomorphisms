module

public import SymPlGH.Core.Finite.FinitePrimaryPrimitiveRootCharacterResidue

/-!
# The additive inclusion of a printed prime-power block

A selected cyclic or two-generator block is an additive image of
`ZMod m` coordinates when every selected generator is killed by `m`.
The map is an actual sum of the printed generators, and each unit
coordinate maps to its designated generator.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- The additive map from one residue coordinate to a generator
killed by that modulus. -/
def zmodGeneratorInclude
    {A : Type*} [AddCommGroup A]
    (m : ℕ) (generator : A)
    (hkill : m • generator = 0) :
    ZMod m →+ A :=
  ZMod.lift m ⟨{
    toFun := fun z => z • generator
    map_zero' := by simp
    map_add' := by
      intro x y
      simp [add_zsmul]
  }, by simpa using hkill⟩

/-- The generator inclusion sends `1` to the generator. -/
@[simp] theorem zmodGeneratorInclude_one
    {A : Type*} [AddCommGroup A]
    (m : ℕ) (generator : A)
    (hkill : m • generator = 0) :
    zmodGeneratorInclude m generator hkill 1 =
      generator := by
  unfold zmodGeneratorInclude
  have hcast : (1 : ZMod m) = ((1 : ℤ) : ZMod m) := by
    norm_num
  rw [hcast]
  rw [ZMod.lift_coe]
  simp

/-- Sum the selected generator images from a complete residue word.
Only the selected generators need have order dividing `m`; the
ambient finite abelian group may have smaller-order factors. -/
def zmodPrintedBlockInclude
    {A : Type*} [AddCommGroup A]
    (m : ℕ) {r : ℕ}
    (selected : Fin r → A)
    (hkill : ∀ j, m • selected j = 0) :
    (Fin r → ZMod m) →+ A where
  toFun coefficients :=
    ∑ j : Fin r,
      zmodGeneratorInclude m (selected j) (hkill j)
        (coefficients j)
  map_zero' := by
    classical
    simp
  map_add' := by
    classical
    intro x y
    simp only [Pi.add_apply, map_add,
      Finset.sum_add_distrib]

/-- The printed block inclusion sends a basis vector to the selected generator. -/
@[simp] theorem zmodPrintedBlockInclude_single_one
    {A : Type*} [AddCommGroup A]
    (m : ℕ) {r : ℕ}
    (selected : Fin r → A)
    (hkill : ∀ j, m • selected j = 0)
    (j : Fin r) :
    zmodPrintedBlockInclude m selected hkill
        (Pi.single j 1) = selected j := by
  classical
  simp [zmodPrintedBlockInclude,
    Pi.single_apply, apply_ite]

end SymPlGH.Core
