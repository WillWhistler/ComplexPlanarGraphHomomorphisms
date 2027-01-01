module

public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Batteries.Data.List.Count
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Isometric exchange of COPY wires

Self-adjointness makes the permuted exchange unitary. A local
exchange that fixes the product of the COPY units also fixes the
product of any number of those units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical InnerProductSpace

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Closed exchange words preserve the product of the units when
their two-wire generator does. -/
theorem physicalExchangeRepresentation_mulVec_unit {n : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
    (braid : SatisfiesAdjacentBraid R) (fixUnit : R *ᵥ (fun _ => 1) = (fun _ => 1))
    (σ : Equiv.Perm (Fin (n + 1))) :
    physicalExchangeRepresentation R square braid σ *ᵥ (fun _ => 1) = (fun _ => 1) := by
  let ρ : Equiv.Perm (Fin (n + 1)) →* _ := physicalExchangeRepresentation R square braid
  let stable : Submonoid (Equiv.Perm (Fin (n + 1))) := {
    carrier := {τ | ρ τ *ᵥ (fun _ => 1) = (fun _ => 1)}
    one_mem' := by
      change ρ 1 *ᵥ (fun _ => 1) = (fun _ => 1)
      simp
    mul_mem' := by
      intro a b ha hb
      change ρ a *ᵥ (fun _ => 1) = (fun _ => 1) at ha
      change ρ b *ᵥ (fun _ => 1) = (fun _ => 1) at hb
      change ρ (a * b) *ᵥ (fun _ => 1) = (fun _ => 1)
      rw [map_mul, ← Matrix.mulVec_mulVec, hb, ha] }
  have included : Submonoid.closure (Set.range (adjacentSwap (n := n))) ≤ stable := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    change physicalExchangeRepresentation R square braid (adjacentSwap i) *ᵥ (fun _ => 1) =
      (fun _ => 1)
    rw [physicalExchangeRepresentation_swap, placedExchange]
    funext x
    simpa only [Matrix.mulVec, dotProduct, mul_one, localizeMatrix_sum_row] using
      congrFun fixUnit (x ∘ adjacentWirePorts i)
  rw [adjacentSwap_closure] at included
  exact included (Submonoid.mem_top σ)

/-- The coherent physical exchange on the coordinate Hilbert space. -/
def physicalExchangeIsometry {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (σ : Equiv.Perm (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1) → C) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1) → C) := by
  let ρ : Equiv.Perm (Fin (n + 1)) →* _ := physicalExchangeRepresentation R square braid
  let f := (Matrix.toLpLinAlgEquiv (R := ℂ) (n := Fin (n + 1) → C) 2).toMonoidHom.comp ρ
  let e : EuclideanSpace ℂ (Fin (n + 1) → C) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1) → C) :=
    { toLinearMap := f σ
      invFun := f σ⁻¹
      left_inv := by
        intro v
        change f σ⁻¹ (f σ v) = v
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := by
        intro v
        change f σ (f σ⁻¹ v) = v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine e.isometryOfInner fun x y => ?_
  change ⟪f σ x, f σ y⟫_ℂ = ⟪x, y⟫_ℂ
  have adj : (f σ).adjoint = f σ⁻¹ := by
    change (ρ σ).toEuclideanLin.adjoint = (ρ σ⁻¹).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      physicalExchangeRepresentation_conjTranspose _ _ _ self]
  rw [← LinearMap.adjoint_inner_right, adj, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

/-- The physical exchange isometry of a permutation acts on a word as the physical exchange
    representation of that permutation. -/
theorem physicalExchangeIsometry_apply {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (σ : Equiv.Perm (Fin (n + 1))) (v : EuclideanSpace ℂ (Fin (n + 1) → C)) :
    physicalExchangeIsometry R square braid self σ v =
      (physicalExchangeRepresentation R square braid σ).toEuclideanLin v :=
  rfl

end SymPlGH.CopyPartition
