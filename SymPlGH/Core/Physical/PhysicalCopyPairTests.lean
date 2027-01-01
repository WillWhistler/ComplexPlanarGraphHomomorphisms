module

public import SymPlGH.Core.LocalCopyProjectionPlacement
public import SymPlGH.Core.FirstPairStabilizer
public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation
public import SymPlGH.Core.TransportedPairTests

/-!
# COPY tests transported on a cable

A self-adjoint exchange that fixes the copied basis vectors commutes
with the first-pair equality test. Exchanges supported entirely off
the pair commute by locality. Together these properties make the
test independent of the permutation used to place it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem firstOfPair_ne_secondOfPair (n : ℕ) : firstOfPair n ≠ secondOfPair n := by
  intro eq
  have impossible : (0 : ℕ) = 1 := congrArg Fin.val eq
  omega

private theorem firstPair_directPlacement (n : ℕ) :
    localizeMatrix (adjacentWirePorts (⟨0, by omega⟩ : Fin (n + 1)))
      (coordinateEqualityProjection (C := C) (K := ℂ) (0 : Fin 2) 1) =
      coordinateEqualityProjection (firstOfPair n) (secondOfPair n) :=
  localizeMatrix_coordinateEqualityProjection _ _ _

/-- Transport a COPY equality test to any pair of physical ports. -/
def physicalCopyPairTest {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (i j : Fin (n + 2)) :
    Matrix (Fin (n + 2) → C) (Fin (n + 2) → C) ℂ :=
  transportedPairTest (physicalExchangeRepresentation R square braid)
    (coordinateEqualityProjection (firstOfPair n) (secondOfPair n)) (firstOfPair_ne_secondOfPair n) i j

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R)

private theorem physicalCopyPairTest_stable
    (self : Rᴴ = R) (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (σ : Equiv.Perm (Fin (n + 2)))
    (stable : (σ (firstOfPair n) = firstOfPair n ∧ σ (secondOfPair n) = secondOfPair n) ∨
      (σ (firstOfPair n) = secondOfPair n ∧ σ (secondOfPair n) = firstOfPair n)) :
    Commute (physicalExchangeRepresentation R square braid σ)
      (coordinateEqualityProjection (firstOfPair n) (secondOfPair n)) := by
  refine commute_firstPair_stabilizer (physicalExchangeRepresentation R square braid) _ ?_ ?_ σ stable
  · rw [physicalExchangeRepresentation_swap, placedExchange, ← firstPair_directPlacement]
    exact (exchange_commute_coordinateEqualityProjection R self fix).map
      (localizeMatrix (adjacentWirePorts (⟨0, by omega⟩ : Fin (n + 1)))).toMonoidHom
  · intro i hi
    rw [physicalExchangeRepresentation_swap, placedExchange, ← firstPair_directPlacement]
    apply localizeMatrix_commute
    intro a b eq
    have clash : i.val + a.val = 0 + b.val := congrArg Fin.val eq
    have hbounded := b.isLt
    omega

/-- Physical exchange carries the COPY equality test to the permuted pair. -/
theorem physicalCopyPairTest_covariant
    (self : Rᴴ = R) (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (σ : Equiv.Perm (Fin (n + 2))) (i j : Fin (n + 2)) :
    conjugateByPermutation (physicalExchangeRepresentation R square braid) σ
      (physicalCopyPairTest R square braid i j) =
      physicalCopyPairTest R square braid (σ i) (σ j) :=
  transportedPairTest_covariant _ _ (physicalCopyPairTest_stable R square braid self fix) σ i j

/-- The physical COPY pair test is symmetric in the two positions. -/
theorem physicalCopyPairTest_symm
    (self : Rᴴ = R) (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (i j : Fin (n + 2)) :
    physicalCopyPairTest R square braid i j = physicalCopyPairTest R square braid j i :=
  transportedPairTest_symm _ _ (physicalCopyPairTest_stable R square braid self fix) i j

/-- The physical COPY pair test of a position with itself is the identity. -/
@[simp] theorem physicalCopyPairTest_same (i : Fin (n + 2)) :
    physicalCopyPairTest R square braid i i = 1 :=
  transportedPairTest_same _ _ _ i

/-- The physical COPY pair test of the first pair is the local equality test. -/
theorem physicalCopyPairTest_first
    (self : Rᴴ = R) (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0) :
    physicalCopyPairTest R square braid (firstOfPair n) (secondOfPair n) =
      coordinateEqualityProjection (firstOfPair n) (secondOfPair n) :=
  transportedPairTest_distinguished _ _ (physicalCopyPairTest_stable R square braid self fix)

/-- Each physical COPY pair test is idempotent. -/
theorem physicalCopyPairTest_idempotent (i j : Fin (n + 2)) :
    physicalCopyPairTest R square braid i j * physicalCopyPairTest R square braid i j =
      physicalCopyPairTest R square braid i j :=
  transportedPairTest_idempotent _ _
    (coordinateEqualityProjection_idempotent (firstOfPair n) (secondOfPair n)) i j

/-- Each physical COPY pair test is self-adjoint. -/
theorem physicalCopyPairTest_adjoint (self : Rᴴ = R) (i j : Fin (n + 2)) :
    (physicalCopyPairTest R square braid i j)ᴴ = physicalCopyPairTest R square braid i j := by
  by_cases eq : i = j
  · subst j
    simp
  unfold physicalCopyPairTest transportedPairTest
  rw [dite_eq_right eq]
  simp only [conjugateByPermutation, Matrix.conjTranspose_mul,
    physicalExchangeRepresentation_conjTranspose _ _ _ self, inv_inv,
    coordinateEqualityProjection_adjoint, mul_assoc]

end SymPlGH.CopyPartition
