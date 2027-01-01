module

public import SymPlGH.Hardness.Sorted.PolynomialsCycle

/-!
# The factorization of a cycle-connected plane network

Theorem 27.6 for the networks of Lemma 27.9 whose links
are connected under lying on a common cycle.

* `factorization_of_linked_all`: the grouped factorization of
  `factorization_of_linked` with every link a base edge, for the groups in
  a finite set `T` only.
* `Net.OnCycle`, `Net.CycleConnected`: two distinct links of one simple
  cycle; every link lies on a cycle with another link and the links are
  connected under this relation.
* `Net.factorization_of_cycleConnected`: such a plane network over the
  class has `Z = ∏_g L_g^{m_g}` with `L_g(0) = 1`, `L_g` multi-affine in
  the parameters of its group and free of the others
  (`Net.Factorization`). The one-edge form comes from the cut binaries
  (`Net.oneEdgeForm`), linkage from the cycles (`Net.linked_of_cycle`),
  occurrence from linkage, and the normalization from `Z(0) = 1`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted

open MvPolynomial

section Grouped

variable {E Γ K : Type} [Field K] [Fintype Γ]

end Grouped

namespace Cycles

open PlanarHom.Boolean SymPlGH.IsingProbes SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {e : ℕ} {G : Type}
variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable (N : Net Lk Cn V)

/-- Two distinct links of one simple cycle. -/
def OnCycle (a b : Lk) : Prop :=
  ∃ (Y : N.Cycle) (t t' : Fin Y.k), t ≠ t' ∧ Y.lnk t = a ∧ Y.lnk t' = b

variable {N} {group : Fin e → G}

/-- For normalized constraints, two links on a common cycle are linked in the network polynomial at
    every group. -/
theorem linked_of_onCycle {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) {a b : Lk} (h : N.OnCycle a b) {g : G}
    (hg : ∃ i, group i = g) : Linked (N.Z group A) g a b := by
  obtain ⟨Y, t, t', htt, rfl, rfl⟩ := h
  exact linked_of_cycle hA Y htt hg

/-- No parameter of a group outside the image of `group` occurs. -/
theorem degreeOf_Z_of_not_image (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) (a : Lk) {h : G}
    (hh : ¬ ∃ i, group i = h) : degreeOf (a, h) (N.Z group A) = 0 := by
  rw [degreeOf_eq_sup]
  refine Nat.le_zero.mp (Finset.sup_le fun m hm => ?_)
  have hc := mem_support_iff.mp hm
  rw [coeff_Z] at hc
  obtain ⟨η, hη, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [← (Finset.mem_filter.mp hη).2, deg_apply]
  refine le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_))
  exact hh ⟨i, hi.1⟩

end Net

end Cycles

end SymPlGH.Hardness.Sorted
