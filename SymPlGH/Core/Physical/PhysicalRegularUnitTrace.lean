module

public import SymPlGH.Core.Physical.PhysicalRegularMatrixModel
public import SymPlGH.Core.Physical.PhysicalExchangeIsometry
public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# The size of the physical regular unit

The coherent exchange fixes the tensor of COPY units.
Closing a partition projector between these units therefore
has the same value as its trace. Inclusion–exclusion gives
this equality for the regular projector as well.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Naturality with a single COPY unit fixes two adjacent units. -/
theorem SatisfiesCopyUnitFlip.fixes_units {R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ}
    (flip : SatisfiesCopyUnitFlip R) : R *ᵥ (fun _ => 1) = (fun _ => 1) := by
  let e (i : Fin 2) (c : C) : (Fin 2 → C) → ℂ :=
    fun x => if x i = c then 1 else 0
  have total (i : Fin 2) : (∑ c, e i c) = fun _ => 1 := by
    funext x
    simp [e]
  calc
    _ = R *ᵥ (∑ c, e 1 c) := by rw [total]
    _ = ∑ c, R *ᵥ e 1 c := Matrix.mulVec_sum R Finset.univ (e 1)
    _ = ∑ c, e 0 c := Finset.sum_congr rfl fun c _ => flip c
    _ = _ := total 0

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "u" => physicalCableUnit (C := C) (n + 2)
local notation "ρ" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "Q" => physicalPartitionProjection (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural

include flip in
private theorem exchange_mul_unit (σ : Equiv.Perm (Fin (n + 2))) : ρ σ * u = u := by
  ext x i
  cases i
  exact congrFun (physicalExchangeRepresentation_mulVec_unit R square braid flip.fixes_units σ) x

include self flip in
private theorem unit_adjoint_mul_exchange (σ : Equiv.Perm (Fin (n + 2))) : uᴴ * ρ σ = uᴴ := by
  have h := congrArg Matrix.conjTranspose (exchange_mul_unit R square braid flip σ⁻¹)
  simpa only [Matrix.conjTranspose_mul, physicalExchangeRepresentation_conjTranspose R square braid self,
    inv_inv] using h

include flip in
/-- Closing a physical partition projector with the COPY
units gives the ordinary operator trace. -/
theorem physicalPartitionProjection_unitClosure (p : Setoid (Fin (n + 2))) :
    (uᴴ * Q p * u) () () = (Q p).trace := by
  obtain ⟨σ, grouped⟩ := exists_grouped_partition p
  have pull : Q p = ρ σ * Q (p.comap σ) * ρ σ⁻¹ :=
    (physicalPartitionProjection_conjugate R square braid self fix natural σ p).symm
  have diag : Q (p.comap σ) = diagonal (partitionTensor (p.comap σ)) := by
    rw [grouped]
    exact physicalPartitionProjection_eq_diagonal_of_adjacentGenerators
      R square braid self fix natural _ (fun _ _ edge => edge.1)
  rw [pull]
  have closed :
      uᴴ * (ρ σ * Q (p.comap σ) * ρ σ⁻¹) * u = uᴴ * Q (p.comap σ) * u := by
    simp only [Matrix.mul_assoc]
    rw [exchange_mul_unit R square braid flip, ← Matrix.mul_assoc (uᴴ) (ρ σ),
      unit_adjoint_mul_exchange R square braid self flip]
  rw [closed, Matrix.trace_mul_comm, ← Matrix.mul_assoc (ρ σ⁻¹), ← map_mul,
    inv_mul_cancel, map_one, Matrix.one_mul, diag, Matrix.trace_diagonal]
  simp [Matrix.mul_apply, physicalCableUnit, Matrix.diagonal_apply]

private def unitClosure : Matrix H H ℂ →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ () ()).comp
    ((mulRightLinearMap (R := ℂ) Unit u).comp
      (mulLeftLinearMap (R := ℂ) H (uᴴ)))

include flip in
/-- The squared norm of the regular unit is the rank of its
physical support projection, expressed as its trace. -/
theorem physicalRegularProductUnit_normSq_eq_trace :
    (ηᴴ * η) () () = Matrix.trace P := by
  let E : Matrix H H ℂ := P
  have idem : E * E = E := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have adj : Eᴴ = E := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have normSq : ηᴴ * η = uᴴ * E * u := by
    change (E * u)ᴴ * (E * u) = uᴴ * E * u
    rw [Matrix.conjTranspose_mul, adj, ← Matrix.mul_assoc (uᴴ * E) E u,
      Matrix.mul_assoc (uᴴ), idem]
  rw [normSq]
  change unitClosure E = E.trace
  rw [show E = P from rfl,
    physicalDistinctTupleProjection_expansion R square braid self fix natural, map_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, Matrix.trace_smul]
  exact congrArg ((-1 : ℂ) ^ s.card • ·)
    (physicalPartitionProjection_unitClosure R square braid self fix natural flip
      (partitionGeneratedByPairs s))

end SymPlGH.CopyPartition
