# Subspace-Theorems provenance

The `ArithmeticHeights/` and `DiophantineApproximation/` Lean modules at the
repository root are copied from Ralf Stephan's
[Subspace-Theorems](https://github.com/rwst/Subspace-Theorems) repository at
commit `30cdebcd87e4d990b3f08e1b3828b3bda7883c06`. The upstream source is
licensed under Apache-2.0; its license text is reproduced in [LICENSE](LICENSE).
The original copyright and author headers remain in every source file.
The sources have been adapted to this repository: docstrings were added to
the public declarations that had none, comments were edited (references to the upstream
development plan were replaced by references to the modules and declarations
they mean), and the four code changes for the final Lean 4.35.0 and Mathlib
release listed below were made. No other code was changed.

This is exactly the transitive local import closure of
`DiophantineApproximation.UnitEquationSeveral`: 47 `ArithmeticHeights`
modules and 94 `DiophantineApproximation` modules, 61,208 source lines in
total at the upstream commit. Every import in the closure is from Mathlib or
another module in the closure. These modules prove `NumberField.finite_setOf_sum_mem_eq_one`.
The root `.gitattributes` excludes only Git's blank-at-EOF whitespace check
for these files, preserving the upstream layout.

The final target is Lean `v4.35.0` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The code changes are:

- `PrekopaLeindler.lean`: rename the local real-weight ENNReal theorem after
  Mathlib acquired the same name for a different weighted theorem.
- `GramCovolume.lean`: import the Mathlib module that now exports the
  orthonormal parallelepiped volume theorem.
- `SUnitTheorem.lean`: import the Mathlib module that now exports the
  finite-rank torsion-quotient theorem.
- `ModuleCovolume.lean`: rewrite the bottom fractional ideal explicitly,
  avoiding a simplifier recursion in the final Mathlib release.

The symmetric planar GH library applies the unit-equation theorem in
[`SymPlGH/Core/AlgebraicPowerSumRigidity.lean`](../../SymPlGH/Core/AlgebraicPowerSumRigidity.lean).
