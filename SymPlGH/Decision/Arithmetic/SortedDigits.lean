module

public import SymPlGH.Decision.Arithmetic.MixedTest
public import Mathlib.Computability.Primrec.Basic

/-!
# The digit exponents of the sorted data

Theorem 41.3, the scalar test with at most six factors (the digit exponents `λ = (1,1,1,3)` when `3 ∤ N`), at
the sorted data shared by the even and the odd branch: four digits at the dyadic tag period `N = 2^(t+1)`, which is
prime to `3`.

* `sortedWeight i`: the weight of the digit `i`, `3` on the distinguished digit `3` and `1` otherwise; primitive
  recursive (`sortedWeight_primrec`).
* `sortedLam = (1,1,1,3)` (`sortedLam_eq`): positive (`sortedLam_pos`), prime to every period prime to `3`
  (`sortedLam_coprime`), and detecting torsion at every positive even period prime to `3`
  (`detectsTorsion_sortedLam`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Arithmetic

/-- **The weight of a digit of the sorted data**: `3` on the distinguished digit `3`, `1` on the other digits. -/
def sortedWeight (i : ℕ) : ℕ := if i = 3 then 3 else 1

/-- **The digit exponents of the sorted data** `λ = (1,1,1,3)` (Theorem 41.3 at `3 ∤ N`), the distinguished digit
last. -/
def sortedLam : Fin 4 → ℕ := fun i => sortedWeight i

/-- The digit exponents of the sorted data are `(1, 1, 1, 3)`. -/
theorem sortedLam_eq : sortedLam = ![1, 1, 1, 3] := by
  funext i
  fin_cases i <;> simp [sortedLam, sortedWeight]

/-- **The test of the sorted data detects torsion** (for Theorem 41.3) at every positive even period prime to `3`, in
particular at the dyadic tag period `2^(t+1)`. -/
theorem detectsTorsion_sortedLam {N : ℕ} (hN : 0 < N) (he : Even N) (h3 : Nat.Coprime 3 N) :
    DetectsTorsion N sortedLam := by
  rw [sortedLam_eq]
  exact detectsTorsion_three hN he h3

/-- The digit exponents of the sorted data are prime to every period prime to `3`. -/
theorem sortedLam_coprime {N : ℕ} (h3 : Nat.Coprime 3 N) (i : Fin 4) : (sortedLam i).Coprime N := by
  rw [sortedLam_eq]
  fin_cases i
  · exact Nat.coprime_one_left N
  · exact Nat.coprime_one_left N
  · exact Nat.coprime_one_left N
  · exact h3

/-- The digit exponents of the sorted data are positive. -/
theorem sortedLam_pos (i : Fin 4) : 0 < sortedLam i := by
  rw [sortedLam_eq]
  fin_cases i <;> decide

/-- The digit weight of the sorted data is primitive recursive. -/
theorem sortedWeight_primrec : Primrec sortedWeight :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const 3) (Primrec.const 1)).of_eq
    fun _ => rfl

end SymPlGH.Decision.Arithmetic
