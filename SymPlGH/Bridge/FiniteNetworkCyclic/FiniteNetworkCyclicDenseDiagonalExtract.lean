module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalProfile

/-!
# Scalar rows from a rectangular Smith diagonal

One scalar equation is emitted for every declared variable. A missing
physical row becomes `0·x=0`; physical rows beyond the width are
checked separately as zero-tail consistency equations.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Extract a canonical scalar equation from the corresponding
physical diagonal row, defaulting a missing row to `0·x=0`. -/
def denseDiagonalEquationAt
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (coordinate : Fin system.1) : Fin modulus × Fin modulus :=
  let row := system.2[coordinate.val]?.getD ([], 0)
  (⟨(row.1[coordinate.val]?.getD 0) % modulus,
      Nat.mod_lt _ hpositive⟩,
    ⟨row.2 % modulus, Nat.mod_lt _ hpositive⟩)

/-- One canonical scalar pair per declared variable, paid by the
unary width of the dense system. -/
def denseDiagonalEquations
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord) :
    List (Fin modulus × Fin modulus) :=
  List.ofFn (denseDiagonalEquationAt modulus hpositive system)

/-- A dense system has as many diagonal equations as its first component says. -/
@[simp] theorem denseDiagonalEquations_length
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord) :
    (denseDiagonalEquations modulus hpositive system).length =
      system.1 := by
  simp [denseDiagonalEquations]

/-- An index into the printed scalar list is the corresponding
declared variable coordinate. -/
theorem denseDiagonalEquations_get
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (coordinate : Fin
      (denseDiagonalEquations modulus hpositive system).length) :
    (denseDiagonalEquations modulus hpositive system)[coordinate.val] =
      denseDiagonalEquationAt modulus hpositive system
        (Fin.cast
          (denseDiagonalEquations_length modulus hpositive system)
          coordinate) := by
  simp [denseDiagonalEquations, Fin.cast]

/-- For an actual canonical row, extraction preserves the literal
diagonal coefficient and target. -/
theorem denseDiagonalEquationAt_present
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (coordinate : Fin system.1)
    (hrow : coordinate.val < system.2.length) :
    (denseDiagonalEquationAt modulus hpositive system coordinate).1.val =
        system.2[coordinate.val].1[coordinate.val]?.getD 0 ∧
      (denseDiagonalEquationAt modulus hpositive system coordinate).2.val =
        system.2[coordinate.val].2 := by
  have hcanonical := hvalid.2 system.2[coordinate.val]
    (List.getElem_mem hrow)
  have hcolumn : coordinate.val <
      system.2[coordinate.val].1.length := by
    rw [hcanonical.1]
    exact coordinate.isLt
  have hcoefficient :
      system.2[coordinate.val].1[coordinate.val] < modulus :=
    hcanonical.2.2 _ (List.getElem_mem hcolumn)
  have htarget : system.2[coordinate.val].2 < modulus :=
    hcanonical.2.1
  simp [denseDiagonalEquationAt,
    List.getElem?_eq_getElem hrow,
    List.getElem?_eq_getElem hcolumn,
    Nat.mod_eq_of_lt hcoefficient,
    Nat.mod_eq_of_lt htarget]

/-- A missing row contributes an unconstrained coordinate. -/
theorem denseDiagonalEquationAt_missing
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (coordinate : Fin system.1)
    (hmissing : system.2.length ≤ coordinate.val) :
    denseDiagonalEquationAt modulus hpositive system coordinate =
      (⟨0, hpositive⟩, ⟨0, hpositive⟩) := by
  have hnone : system.2[coordinate.val]? = none :=
    List.getElem?_eq_none (by omega)
  simp [denseDiagonalEquationAt, hnone, Nat.zero_mod]

/-- Targets on physical rows beyond the declared variable width
must vanish for the diagonal system to be consistent. -/
def DenseDiagonalZeroTail (system : DenseSystemWord) : Prop :=
  ∀ (rowIndex : ℕ) (hrow : rowIndex < system.2.length),
    system.1 ≤ rowIndex → (system.2[rowIndex]'hrow).2 = 0

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
