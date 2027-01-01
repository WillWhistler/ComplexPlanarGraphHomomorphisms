module

public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram

/-!
# Symmetry of a quadratic generator Gram table

The polarization of a function on an additive commutative group is
symmetric by its defining quotient. This fact does not require the
function to satisfy the quadratic-phase axioms. The numeric Gram
printer can use it when relating its canonical residue rows to the
semantic generator table.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- The polarization of a phase on a subgroup is symmetric. -/
theorem groupCopyPolarization_symm
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ) (x y : L) :
    groupCopyPolarization L phase x y =
      groupCopyPolarization L phase y x := by
  unfold groupCopyPolarization
  rw [add_comm x y, mul_comm (phase x) (phase y)]

/-- Any canonical residue table whose powers are the physical
polarizations of a generator family is symmetric. This is the
interface needed to turn a source-printed Gram word into a pivot
state with an explicit symmetric-row invariant. -/
theorem groupCopyGeneratorGram_residue_symm
    {X : Type*} [AddCommGroup X]
    {I : Type*} (L : AddSubgroup X) (phase : L → ℂ)
    (generator : I → L)
    (modulus : ℕ) (root : ℂ)
    (hroot : IsPrimitiveRoot root modulus)
    (residue : I → I → ℕ)
    (hcanonical : ∀ i j, residue i j < modulus)
    (hpolar : ∀ i j,
      root ^ residue i j =
        groupCopyPolarization L phase (generator i) (generator j))
    (i j : I) :
    residue i j = residue j i := by
  apply hroot.pow_inj (hcanonical i j) (hcanonical j i)
  rw [hpolar i j, hpolar j i]
  exact groupCopyPolarization_symm L phase _ _

end SymPlGH.Core
