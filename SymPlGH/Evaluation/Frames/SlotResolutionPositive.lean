module

public import SymPlGH.Evaluation.Frames.SlotResolution
public import SymPlGH.Core.Physical.PhysicalDistinctTupleWeightedTrace

/-!
# The regular range of a full frame is nonzero (Section 13)

With as many slots of each sort as points of its code, the slots can be filled by distinct
points of the right sorts (a bijection of the slots with the points of the fused code preserving
sorts). The trace of the regular projection on the sector is the number of such fillings
(`physicalDistinctTupleProjection_weighted_trace`, with the sort projection as weight, moved by
the exchanges as `fusedExchange_sortProjection` says), hence nonzero; so every slot resolution
has a nonzero range.

* `CodeFamily.regularProjectionOn_trace`, `CodeFamily.regularProjectionOn_ne_zero`,
  `CodeFamily.SlotResolution.pos`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Classical

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The trace of the regular projection on a sector** counts the injective fillings of the
slots by points of the right sorts. -/
theorem regularProjectionOn_trace {n : ℕ} (sort : Fin (n + 2) → σ) :
    (F.regularProjectionOn sort).trace =
      ∑ x : Fin (n + 2) → F.Pt,
        if Function.Injective x then (if ∀ i, (x i).1 = sort i then (1 : ℂ) else 0) else 0 := by
  have step : (F.regularProjectionOn sort).trace = (F.sortProjection sort * F.fQ n).trace := by
    change ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, F.sectorMat_range sort, Matrix.trace_mul_comm]
  rw [step]
  refine physicalDistinctTupleProjection_weighted_trace (F.fused.selfPorts ())
    (F.fused.selfPorts_square ()) (F.fused.selfPorts_braid ()) (F.fused.selfPorts_adjoint ())
    (F.fused.selfPorts_fix ()) (F.fused.selfPorts_natural ())
    (fun v => if ∀ i, (v i).1 = sort i then 1 else 0) ?_
  intro π
  have h := F.fusedExchange_sortProjection n π sort
  have w : (diagonal fun v : Fin (n + 2) → F.Pt => if ∀ i, (v (π i)).1 = sort i then (1 : ℂ) else 0) =
      F.sortProjection (fun i => sort (π⁻¹ i)) := by
    rw [sortProjection]
    congr 1
    funext v
    have iff : (∀ i, (v (π i)).1 = sort i) ↔ ∀ i, (v i).1 = sort (π⁻¹ i) := by
      constructor
      · intro hv i
        have := hv (π⁻¹ i)
        simpa using this
      · intro hv i
        have := hv (π i)
        simpa using this
    simp only [iff]
  change F.fρ n π * F.sortProjection sort = _
  rw [h]
  exact congrArg (· * F.fρ n π) w.symm

/-- With as many slots of each sort as points, some injective filling of the slots by points
of the right sorts exists. -/
theorem exists_sorted_filling {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∃ x : Fin (n + 2) → F.Pt, Function.Injective x ∧ ∀ i, (x i).1 = sort i := by
  let e : ∀ s, {i : Fin (n + 2) // sort i = s} ≃ F.X s := fun s =>
    (slotEquiv sort s).symm.trans ((finCongr (full s)).trans (Fintype.equivFin (F.X s)).symm)
  let E : Fin (n + 2) ≃ F.Pt := (Equiv.sigmaFiberEquiv sort).symm.trans (Equiv.sigmaCongrRight e)
  exact ⟨E, E.injective, fun i => rfl⟩

/-- **The regular range of a full frame is nonzero.** -/
theorem regularProjectionOn_ne_zero {n : ℕ} (sort : Fin (n + 2) → σ)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : F.regularProjectionOn sort ≠ 0 := by
  intro zero
  have tr := F.regularProjectionOn_trace sort
  rw [zero, Matrix.trace_zero] at tr
  obtain ⟨x₀, inj, sorted⟩ := F.exists_sorted_filling sort full
  have cast : ∀ x : Fin (n + 2) → F.Pt,
      (if Function.Injective x then (if ∀ i, (x i).1 = sort i then (1 : ℂ) else 0) else 0) =
        ((if Function.Injective x ∧ ∀ i, (x i).1 = sort i then 1 else 0 : ℕ) : ℂ) := by
    intro x
    by_cases a : Function.Injective x <;> by_cases b : ∀ i, (x i).1 = sort i <;> simp [a, b]
  simp only [cast] at tr
  rw [← Nat.cast_sum, eq_comm, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at tr
  have := tr x₀ (Finset.mem_univ _)
  simp [inj, sorted] at this

/-- **A slot resolution of a full frame has a nonzero range.** -/
theorem SlotResolution.pos {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine absurd ?_ (F.regularProjectionOn_ne_zero sort full)
    rw [← R.range]
    ext x y
    simp [Matrix.mul_apply]
  · exact hk

end SymPlGH.Evaluation.Frames.CodeFamily
