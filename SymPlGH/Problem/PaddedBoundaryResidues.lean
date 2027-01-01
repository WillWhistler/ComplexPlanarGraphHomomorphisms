module

public import SymPlGH.Problem.Local.LocalPeriodRawType

/-!
# Full-period padding at private vertices

A private vertex in a component with a terminal has an incidence.
Parallel full-period bundles increase these degrees without
changing any pin value or the legal residue at any site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem incident_of_endpointWalk {V E : Type*} {src dst : E → V} {v t : V}
    (different : v ≠ t) (path : Relation.EqvGen (EndpointStep src dst) v t) :
    ∃ e, src e = v ∨ dst e = v := by
  by_contra noOccurrence
  have noSource (e : E) : src e ≠ v := fun h => noOccurrence ⟨e,Or.inl h⟩
  have noTarget (e : E) : dst e ≠ v := fun h => noOccurrence ⟨e,Or.inr h⟩
  have invariant {a b : V} (walk : Relation.EqvGen (EndpointStep src dst) a b) :
      a = v ↔ b = v := by
    induction walk with
    | rel a b step =>
      obtain ⟨e,rfl,rfl⟩ := step
      exact iff_of_false (noSource e) (noTarget e)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact different ((invariant path).mp rfl).symm

namespace PlaneInput.ReachesBoundary

variable {g : PlaneInput} {n : ℕ} {ports : Fin n ↪ ShoreVertices g.val}
    (reaches : g.ReachesBoundary ports)

include reaches

/-- Every left vertex that is not a port has positive degree. -/
theorem leftDegree_positive (v : Fin g.val.leftVertices) (privateSite : Sum.inl v ∉ Set.range ports) :
    0 < g.val.leftDegree v := by
  obtain ⟨terminal,mem,path⟩ := reaches (.inl v)
  have different : (Sum.inl v : ShoreVertices g.val) ≠ terminal := fun eq => privateSite (eq ▸ mem)
  obtain ⟨e,source | target⟩ := incident_of_endpointWalk different path
  · apply Finset.card_pos.mpr
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val (Sum.inl.inj source)⟩⟩
  · cases target

/-- Every right vertex that is not a port has positive degree. -/
theorem rightDegree_positive (v : Fin g.val.rightVertices) (privateSite : Sum.inr v ∉ Set.range ports) :
    0 < g.val.rightDegree v := by
  obtain ⟨terminal,mem,path⟩ := reaches (.inr v)
  have different : (Sum.inr v : ShoreVertices g.val) ≠ terminal := fun eq => privateSite (eq ▸ mem)
  obtain ⟨e,source | target⟩ := incident_of_endpointWalk different path
  · cases source
  · apply Finset.card_pos.mpr
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val (Sum.inr.inj target)⟩⟩

end PlaneInput.ReachesBoundary

namespace ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget R word)

theorem degree_add_multiple (order period degree count : ℕ) (divides : order ∣ period) :
    degree % order = (degree + period * count) % order := by
  have neutral : (period * count) ≡ 0 [MOD order] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left divides count)
  change degree ≡ (degree + period * count) [MOD order]
  simpa only [add_zero] using (Nat.ModEq.refl degree).add neutral.symm

/-- Parallel bundles containing a multiple of both residue orders
keep the marks and the original ordered ports. -/
def replicatePeriodicBundles (period : ℕ) (leftOrder : R.leftOrder ∣ period)
    (rightOrder : R.rightOrder ∣ period) (extra : Fin G.input.graph.val.edges.length → ℕ) :
    ResidueBoundaryGadget R word where
  input := G.input.replicateEdgeOccurrences (fun e => 1 + period * extra e)
  ports := G.ports
  typed := G.typed
  ordered := G.ordered.replicateEdgeOccurrences G.input.graph _
  legal := by
    constructor
    · intro v interior
      change Fin G.input.graph.val.leftVertices at v
      change ((G.input.leftMarks v).map R.left_grade).sum % R.leftOrder =
        (G.input.graph.val.replicateEdgeOccurrences (fun e => 1 + period * extra e)).leftDegree v % R.leftOrder
      rw [GraphCode.leftDegree_periodicReplicate]
      exact (G.legal.1 v interior).trans (degree_add_multiple _ _ _ _ leftOrder)
    · intro v interior
      change Fin G.input.graph.val.rightVertices at v
      change ((G.input.rightMarks v).map R.right_grade).sum % R.rightOrder =
        (G.input.graph.val.replicateEdgeOccurrences (fun e => 1 + period * extra e)).rightDegree v % R.rightOrder
      rw [GraphCode.rightDegree_periodicReplicate]
      exact (G.legal.2 v interior).trans (degree_add_multiple _ _ _ _ rightOrder)

/-- Replicating periodic bundles keeps the tensor. -/
theorem replicatePeriodicBundles_tensor (period : ℕ) (leftOrder : R.leftOrder ∣ period)
    (rightOrder : R.rightOrder ∣ period) (extra : Fin G.input.graph.val.edges.length → ℕ)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    (G.replicatePeriodicBundles period leftOrder rightOrder extra).tensor = G.tensor := by
  funext colour
  by_cases fits : ∀ i, shoreSide (colour i) = word i
  · simp only [tensor,ite_eq_left fits,replicatePeriodicBundles]
    exact pinnedValue_periodicReplicateEdgeOccurrences G.input period periodic extra _ _
  · simp only [tensor,ite_eq_right fits]

private theorem degree_after_const (degree period extra : ℕ) (hDegree : 0 < degree) (hPeriod : 0 < period) :
    extra < degree + period * (degree * extra) := by
  have first : extra ≤ degree * extra := by
    simpa only [one_mul] using Nat.mul_le_mul_right extra (show 1 ≤ degree from hDegree)
  have second : degree * extra ≤ period * (degree * extra) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (degree * extra) (show 1 ≤ period from hPeriod)
  omega

/-- A common full-period copy count supplies any prescribed number
of private incidences, without changing the tensor. -/
theorem exists_room_in_periodicBundles (period : ℕ) (periodPositive : 0 < period)
    (leftOrder : R.leftOrder ∣ period) (rightOrder : R.rightOrder ∣ period)
    (periodic : ∀ x y, P.block x y ^ period = 1)
    (reaches : G.input.graph.ReachesBoundary G.ports)
    (leftNeed : Fin G.input.graph.val.leftVertices → ℕ)
    (rightNeed : Fin G.input.graph.val.rightVertices → ℕ) :
    ∃ extra : ℕ,
      let H := G.replicatePeriodicBundles period leftOrder rightOrder (fun _ => extra)
      H.tensor = G.tensor ∧
      (∀ v, Sum.inl v ∉ Set.range G.ports → leftNeed v < H.input.graph.val.leftDegree v) ∧
      (∀ v, Sum.inr v ∉ Set.range G.ports → rightNeed v < H.input.graph.val.rightDegree v) := by
  let extra := (∑ v, leftNeed v) + ∑ v, rightNeed v
  refine ⟨extra, G.replicatePeriodicBundles_tensor period leftOrder rightOrder _ periodic, ?_, ?_⟩
  · intro v inner
    have bound : leftNeed v ≤ extra := (Finset.single_le_sum (f := leftNeed)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (Nat.le_add_right _ _)
    change leftNeed v <
      (G.input.graph.val.replicateEdgeOccurrences (fun _ => 1 + period * extra)).leftDegree v
    rw [GraphCode.leftDegree_periodicReplicate,Finset.sum_const,nsmul_eq_mul]
    exact bound.trans_lt (degree_after_const _ _ _ (reaches.leftDegree_positive v inner) periodPositive)
  · intro v inner
    have bound : rightNeed v ≤ extra := (Finset.single_le_sum (f := rightNeed)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (Nat.le_add_left _ _)
    change rightNeed v <
      (G.input.graph.val.replicateEdgeOccurrences (fun _ => 1 + period * extra)).rightDegree v
    rw [GraphCode.rightDegree_periodicReplicate,Finset.sum_const,nsmul_eq_mul]
    exact bound.trans_lt (degree_after_const _ _ _ (reaches.rightDegree_positive v inner) periodPositive)

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
