module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Logic.Equiv.Sigma

/-!
# Linear equations represented by fixed-modulus cyclic words

Each numeric row is interpreted as a sparse linear equation over the
fixed ring `ZMod modulus`. Repeated variable entries retain their
multiplicity. The numeric validity conditions remain part of solution
semantics, including for empty systems.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The sparse left side of a numeric equation over the fixed cyclic
ring. Defaulted indexing is total; `SystemValid` checks the indices
of every term before the equation is used as a solver input. -/
def linearRowValue (modulus : ℕ) (labels : List ℕ)
    (terms : List (ℕ × ℕ)) : ZMod modulus :=
  (terms.map fun term =>
    (term.2 : ZMod modulus) *
      ((labels[term.1]?.getD 0 : ℕ) : ZMod modulus)).sum

/-- Casting the numeric sparse sum into `ZMod` gives the linear-row
value, even when a variable occurs more than once. -/
theorem linearRowValue_eq_natCast (modulus : ℕ)
    (labels : List ℕ) (terms : List (ℕ × ℕ)) :
    linearRowValue modulus labels terms =
      (((terms.map fun term =>
        term.2 * (labels[term.1]?.getD 0)).sum : ℕ) :
          ZMod modulus) := by
  simp [linearRowValue, Function.comp_def, Nat.cast_mul]

/-- For a canonical target residue, the numeric modular equation is
equivalent to equality in the fixed cyclic ring. -/
theorem linearRowValue_eq_target_iff
    (modulus : ℕ) (labels : List ℕ)
    (row : List (ℕ × ℕ) × ℕ)
    (htarget : row.2 < modulus) :
    linearRowValue modulus labels row.1 =
        (row.2 : ZMod modulus) ↔
      ((row.1.map fun term =>
        term.2 * (labels[term.1]?.getD 0)).sum % modulus) = row.2 := by
  rw [linearRowValue_eq_natCast,
    ZMod.natCast_eq_natCast_iff']
  simp only [Nat.mod_eq_of_lt htarget]

/-- The contract's numeric solution predicate is precisely the
canonical sparse linear system over `ZMod modulus`. -/
theorem systemSolution_iff_linearRows
    (modulus : ℕ) (system : SystemWord)
    (labels : List ℕ) :
    SystemSolution modulus system labels ↔
      SystemValid modulus system ∧
      labels.length = system.1 ∧
      (∀ label ∈ labels, label < modulus) ∧
      ∀ row ∈ system.2,
        linearRowValue modulus labels row.1 =
          (row.2 : ZMod modulus) := by
  constructor
  · rintro ⟨hvalid, hlength, hlabels, hrows⟩
    refine ⟨hvalid, hlength, hlabels, ?_⟩
    intro row hrow
    exact (linearRowValue_eq_target_iff modulus labels row
      ((hvalid.2 row hrow).1)).2 (hrows row hrow)
  · rintro ⟨hvalid, hlength, hlabels, hrows⟩
    refine ⟨hvalid, hlength, hlabels, ?_⟩
    intro row hrow
    exact (linearRowValue_eq_target_iff modulus labels row
      ((hvalid.2 row hrow).1)).1 (hrows row hrow)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
