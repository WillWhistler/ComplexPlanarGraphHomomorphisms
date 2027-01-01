module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSystem

/-!
# Solution semantics of dense fixed-cyclic normalization

The dense word has a unary-paid width, one canonical coefficient per
column, and the original row targets. On a valid sparse source, its
numeric solution predicate is exactly the original one. Invalid
sparse words remain the responsibility of the source validator.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Canonical fixed-width rows over the fixed cyclic modulus. -/
def DenseSystemValid (modulus : ℕ)
    (system : DenseSystemWord) : Prop :=
  0 < modulus ∧
    ∀ row ∈ system.2,
      row.1.length = system.1 ∧
        row.2 < modulus ∧
          ∀ coefficient ∈ row.1, coefficient < modulus

/-- Numeric solutions of a canonical dense cyclic system. -/
def DenseSystemSolution (modulus : ℕ)
    (system : DenseSystemWord) (labels : List ℕ) : Prop :=
  DenseSystemValid modulus system ∧
    labels.length = system.1 ∧
    (∀ label ∈ labels, label < modulus) ∧
      ∀ row ∈ system.2,
        denseCyclicRowValue modulus system.1 row.1 labels =
          (row.2 : ZMod modulus)

/-- A valid sparse source prints a valid fixed-width dense word. -/
theorem denseCyclicSystem_valid
    (modulus : ℕ) (system : SystemWord)
    (hvalid : SystemValid modulus system) :
    DenseSystemValid modulus (denseCyclicSystem modulus system) := by
  refine ⟨hvalid.1, ?_⟩
  intro denseRow hdense
  obtain ⟨sparseRow, hsparse, rfl⟩ := List.mem_map.mp hdense
  refine ⟨denseCyclicCoefficients_length modulus system.1
      sparseRow.1, (hvalid.2 sparseRow hsparse).1, ?_⟩
  exact denseCyclicCoefficients_bound modulus system.1
    sparseRow.1 hvalid.1

/-- For a source that has passed the numeric validity check, dense
normalization preserves every canonical solution, including repeated
terms, empty rows and zero dimension. -/
theorem denseCyclicSystem_solution_iff
    (modulus : ℕ) (system : SystemWord)
    (hvalid : SystemValid modulus system)
    (labels : List ℕ) :
    DenseSystemSolution modulus
        (denseCyclicSystem modulus system) labels ↔
      SystemSolution modulus system labels := by
  rw [systemSolution_iff_linearRows]
  constructor
  · rintro ⟨_, hlength, hbounds, hrows⟩
    refine ⟨hvalid, hlength, hbounds, ?_⟩
    intro row hrow
    have hdense : denseCyclicRow modulus system.1 row ∈
        (denseCyclicSystem modulus system).2 :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    have heq := hrows _ hdense
    exact (denseCyclicRowValue_eq_sparse modulus system.1 row labels
      (fun term hterm => ((hvalid.2 row hrow).2 term hterm).1)).symm.trans
        heq
  · rintro ⟨_, hlength, hbounds, hrows⟩
    refine ⟨denseCyclicSystem_valid modulus system hvalid,
      hlength, hbounds, ?_⟩
    intro row hrow
    obtain ⟨sparseRow, hsparse, rfl⟩ :=
      List.mem_map.mp hrow
    have heq := hrows sparseRow hsparse
    exact (denseCyclicRowValue_eq_sparse modulus system.1
      sparseRow labels
        (fun term hterm =>
          ((hvalid.2 sparseRow hsparse).2 term hterm).1)).trans heq

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
