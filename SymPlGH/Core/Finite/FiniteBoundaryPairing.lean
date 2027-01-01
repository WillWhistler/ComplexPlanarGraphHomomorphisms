module

public import SymPlGH.Core.Finite.FiniteTensor
public import Mathlib

/-!
# Ordinary contraction across a reversed finite boundary

When two ordered planar boundary circles are glued, the second port
order is reversed. This file records the finite tensor contraction as
a bilinear map. It is purely algebraic; the existence and planarity of
the glued diagram are separate statements.
-/

@[expose] public section

namespace SymPlGH


variable {F : Type} [Field F] {d : ℕ}

/-- A tensor on `n` ordinary finite-domain boundary ports. -/
abbrev boundaryTensor (n : ℕ) : Type :=
  (Fin n → Domain d) → F

/-- Sum over assignments matched in reverse cyclic order. -/
def reversedBoundaryPairing (n : ℕ)
    (first second : boundaryTensor (F := F) (d := d) n) : F :=
  ∑ assignment : Fin n → Domain d,
    first assignment * second (assignment ∘ Fin.rev)

/-- Linear dependence on the context tensor. -/
def reversedBoundaryPairingRight (n : ℕ)
    (first : boundaryTensor (F := F) (d := d) n) :
    boundaryTensor (F := F) (d := d) n →ₗ[F] F where
  toFun := reversedBoundaryPairing n first
  map_add' := by
    intro x y
    simp [reversedBoundaryPairing, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    change reversedBoundaryPairing n first (t • x) =
      t * reversedBoundaryPairing n first x
    simp only [reversedBoundaryPairing, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro assignment _
    ring

/-- Bilinearity of ordinary reversed-boundary contraction. -/
def reversedBoundaryPairingBilinear (n : ℕ) :
    boundaryTensor (F := F) (d := d) n →ₗ[F]
      boundaryTensor (F := F) (d := d) n →ₗ[F] F where
  toFun := reversedBoundaryPairingRight n
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro context
    change reversedBoundaryPairing n (x + y) context =
      reversedBoundaryPairing n x context +
        reversedBoundaryPairing n y context
    simp [reversedBoundaryPairing, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro context
    change reversedBoundaryPairing n (t • x) context =
      t * reversedBoundaryPairing n x context
    simp only [reversedBoundaryPairing, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro assignment _
    ring

/-- The bilinear reversed boundary pairing applied to two tensors is their reversed boundary
    pairing. -/
@[simp] theorem reversedBoundaryPairingBilinear_apply (n : ℕ)
    (first second : boundaryTensor (F := F) (d := d) n) :
    reversedBoundaryPairingBilinear n first second =
      reversedBoundaryPairing n first second := rfl

end SymPlGH
