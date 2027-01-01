module

public import SymPlGH.Core.Matrix.MatrixPassageNaturality
public import SymPlGH.Core.Physical.PhysicalCopyPartitionComparison

/-!
# Naturality of the physical regular projection

Naturality of the consecutive exchanges and one placed COPY
test propagates to all transported COPY tests and to their
linear algebra. In particular the passage restricts to the
distinct-tuple projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R)

variable (pass : Matrix (Y × (Fin (n + 2) → C)) ((Fin (n + 2) → C) × Y) ℂ)
variable (adjacent : ∀ i : Fin (n + 1), MatrixPassNatural pass pass (placedExchange R i))

include adjacent in
/-- Every coherent exchange is natural once the local exchanges are natural. -/
theorem physicalExchangeRepresentation_passNatural (σ : Perm (Fin (n + 2))) :
    MatrixPassNatural pass pass (physicalExchangeRepresentation (n := n + 1) R square braid σ) := by
  let exchange : Perm (Fin (n + 2)) →* Matrix (Fin (n + 2) → C) (Fin (n + 2) → C) ℂ :=
    physicalExchangeRepresentation (n := n + 1) R square braid
  let naturalPermutations : Submonoid (Perm (Fin (n + 2))) :=
    { carrier := {τ | MatrixPassNatural pass pass (exchange τ)}
      one_mem' := by
        change MatrixPassNatural pass pass (exchange 1)
        rw [map_one exchange]
        exact MatrixPassNatural.one (U := (Fin (n + 2) → C)) (Y := Y) pass
      mul_mem' := by
        intro a b ha hb
        change MatrixPassNatural pass pass (exchange (a * b))
        rw [map_mul exchange]
        exact MatrixPassNatural.mul ha hb }
  have generator : Set.range (adjacentSwap (n := n + 1)) ⊆ naturalPermutations := by
    rintro _ ⟨i, rfl⟩
    suffices exchange (adjacentSwap i) = placedExchange R i by
      change MatrixPassNatural pass pass (exchange (adjacentSwap i))
      rw [this]
      exact adjacent i
    exact physicalExchangeRepresentation_swap R square braid i
  have closure := Submonoid.closure_le.mpr generator
  rw [adjacentSwap_closure] at closure
  exact closure (Submonoid.mem_top σ)

variable (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (firstTest : MatrixPassNatural pass pass
    (coordinateEqualityProjection (C := C) (K := ℂ) (firstOfPair n) (secondOfPair n)))

include adjacent self fix firstTest in
private theorem transported_physicalCopyPairTest_passNatural
    (i j : Fin (n + 2)) :
    MatrixPassNatural pass pass (physicalCopyPairTest R square braid i j) := by
  by_cases same : i = j
  · subst j
    rw [physicalCopyPairTest_same (n := n) R square braid i]
    exact MatrixPassNatural.one (U := (Fin (n + 2) → C)) (Y := Y) pass
  let a := firstOfPair n
  let b := secondOfPair n
  let source : Fin 2 → Fin (n + 2) := ![a, b]
  let target : Fin 2 → Fin (n + 2) := ![i, j]
  have distinct : a ≠ b := by
    intro h
    have clash : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have sourceInjective : source.Injective := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp_all [source, Ne.symm distinct]
  have targetInjective : target.Injective := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp_all [target]
  obtain ⟨σ, move⟩ := Perm.exists_extending_pair source target sourceInjective targetInjective
  have first : σ a = i := move 0
  have second : σ b = j := move 1
  have mapped := physicalCopyPairTest_covariant R square braid self fix σ a b
  rw [first, second] at mapped
  rw [← mapped, conjugateByPermutation, physicalCopyPairTest_first R square braid self fix]
  exact ((physicalExchangeRepresentation_passNatural R square braid pass adjacent σ).mul firstTest).mul
    (physicalExchangeRepresentation_passNatural R square braid pass adjacent σ⁻¹)

include adjacent self fix firstTest in
/-- The whole equality-test algebra is natural for the carrier passage. -/
theorem physicalEqualityAlgebra_le_naturalPassageAlgebra :
    physicalEqualityAlgebra (n := n) R square braid ≤ naturalPassageAlgebra pass := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact transported_physicalCopyPairTest_passNatural R square braid pass adjacent self fix firstTest i j

variable (copy : SatisfiesCopyNaturality R)

include adjacent firstTest in
/-- The physical regular projection is natural for the carrier passage. -/
theorem physicalDistinctTupleProjection_passNatural :
    MatrixPassNatural pass pass
      (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix copy)) :=
  physicalEqualityAlgebra_le_naturalPassageAlgebra R square braid pass adjacent self fix firstTest
    (physicalDistinctTupleProjection R square braid self fix copy).property

end SymPlGH.CopyPartition
