module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly

/-!
# Quadratic expansion of selected ordered Boolean ports

The same source variable can occupy several ordered ports of one
constraint. Its one-hot variable assignment then selects several
local basis vectors. The resulting mod-four phase includes one polar
term for every earlier/later selected port pair.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical BigOperators

/-- The local basis vector at one selected numeric port. Invalid
numeric ports contribute zero. -/
def selectedPortVector {n : ℕ}
    (selected : Fin n → Bool) (p : ℕ) : Fin n → ZMod 2 :=
  if hp : p < n then
    if selected ⟨p, hp⟩ then Pi.single ⟨p, hp⟩ 1 else 0
  else 0

/-- The selected port vectors over `range n` sum to the indicator vector of the selection. -/
theorem selectedPortVector_sum {n : ℕ}
    (selected : Fin n → Bool) :
    (∑ p ∈ Finset.range n, selectedPortVector selected p) =
      fun p => if selected p then 1 else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  funext p
  classical
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single p]
  · simp [selectedPortVector, ite_apply]
  · intro q _ hqp
    simp [selectedPortVector, ite_apply,
      Pi.single_eq_of_ne hqp.symm]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

/-- On the selected port vector at a port, the quadratic form is its value on the unit vector there
    when the port is selected, and zero otherwise. -/
theorem selectedPortVector_phase
    {n : ℕ} {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C)
    (selected : Fin n → Bool) (p : Fin n) :
    Q (selectedPortVector selected p.val) =
      if selected p then Q (Pi.single p 1) else 0 := by
  by_cases hselected : selected p = true
  · simp [selectedPortVector, hselected]
  · simp [selectedPortVector, hselected, Q.map_zero]

/-- On two selected port vectors, the bilinear form is its value on the two unit vectors when both
    ports are selected, and zero otherwise. -/
theorem selectedPortVector_polar
    {n : ℕ} (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (selected : Fin n → Bool) (p q : Fin n) :
    C (selectedPortVector selected p.val)
      (selectedPortVector selected q.val) =
        if selected p && selected q then
          C (Pi.single p 1) (Pi.single q 1) else 0 := by
  by_cases hp : selected p = true <;>
    by_cases hq : selected q = true <;>
    simp [selectedPortVector, hp, hq]

/-- Exact ordered-port expansion, valid when selected ports repeat the
same source variable in a constraint scope. -/
theorem BooleanModFourQuadratic.selected_port_expansion
    {n : ℕ} {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C)
    (selected : Fin n → Bool) :
    Q (fun p => if selected p then 1 else 0) =
      (∑ p ∈ Finset.range n,
        Q (selectedPortVector selected p)) +
        ∑ q ∈ Finset.range n,
          ∑ p ∈ Finset.range q,
            evenLift (C (selectedPortVector selected p)
              (selectedPortVector selected q)) := by
  rw [← selectedPortVector_sum selected]
  exact Q.rangeSum_expansion (selectedPortVector selected) n

end SymPlGH.Core
