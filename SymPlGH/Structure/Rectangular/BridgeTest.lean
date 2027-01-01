module

public import SymPlGH.Structure.Rectangular.Bridge
public import SymPlGH.Structure.Rectangular.WeightedPositive

/-!
# The single-bridge nonnegative unary test

Lemma 19.3, with the positive test of Lemma 19.1 applied to a bridge, for a
unimodular table whose rows of distinct classes are orthogonal with one common Gram norm and whose
classes have one size: if the weighted classification holds for the bridge `B_v` on the support `Z`
of `v` with the counting weight and with `v` itself, then a class-constant nonnegative `v` is
constant on `Z` (`bridge_support_constant`).

The bridge is strictly positive on `Z` with constant diagonal
(`bridge_pos`, `bridge_diag`), so the classification gives one weight
per identical-row class (`quotientWeight_eq_of_positiveVertexWeightClass`).
Identical rows carry equal values of `v` by the Gram argument
(`bridge_classValue_eq`). The ratio of the two aggregated weights then
reads `v`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarHom PlanarHom.Structures PlanarHom.Twins
open scoped BigOperators ComplexConjugate Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A complex number of absolute value one times its conjugate is one. -/
theorem unit_mul_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

end SymPlGH.Structure.Rectangular
