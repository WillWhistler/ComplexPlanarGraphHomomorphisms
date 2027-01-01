module

public import PlanarHom.PlanarEmbedding
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cut a literal arc at its final entry into a collared disc

An arc from outside the closed outer disc to the open interior
has a last contact with the outer shell. The retained terminal
segment lies inside thereafter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable (H : Plane ≃ₜ Plane) (r : ℝ) (arc : C(I,Plane))

/-- The final boundary contact is an actual parameter of the original
arc. Its terminal piece has no other outer-shell contact. -/
theorem exists_closedDisk_finalEntry
    (startsOutside : arc 0 ∉ H '' Metric.closedBall (0 : Plane) r)
    (endsInside : arc 1 ∈ H '' Metric.ball (0 : Plane) r) :
    ∃ cut : I, Inside cut ∧ arc cut ∈ H '' Metric.sphere (0 : Plane) r ∧
      ∀ t : I, cut < t → arc t ∈ H '' Metric.ball (0 : Plane) r := by
  let radius (t : I) := dist (H.symm (arc t)) 0
  have continuous : Continuous radius := (H.symm.continuous.comp arc.continuous).dist continuous_const
  have start : r < radius 0 := by
    apply lt_of_not_ge
    intro low
    exact startsOutside ⟨H.symm (arc 0),by rw [Metric.mem_closedBall]; exact low,H.apply_symm_apply _⟩
  have finish : radius 1 < r := by
    rcases endsInside with ⟨p,inside,hit⟩
    change dist (H.symm (arc 1)) 0 < r
    rw [← hit,H.symm_apply_apply]
    simpa only [Metric.mem_ball] using inside
  let contacts := radius ⁻¹' ({r} : Set ℝ)
  have compact : IsCompact contacts := isCompact_univ.of_isClosed_subset
    (isClosed_singleton.preimage continuous) (Set.subset_univ _)
  have someContact : contacts.Nonempty := by
    have zeroBefore : (0 : I) ≤ 1 := by change (0 : ℝ) ≤ 1; exact zero_le_one
    have reached := intermediate_value_Icc' zeroBefore continuous.continuousOn ⟨finish.le,start.le⟩
    obtain ⟨t,_,hit⟩ := reached
    exact ⟨t,hit⟩
  obtain ⟨cut,hit,last⟩ := compact.exists_isMaxOn someContact (f := id) continuous_id.continuousOn
  have exactRadius : radius cut = r := hit
  have notFirst : cut ≠ 0 := by
    rintro rfl
    exact start.ne' exactRadius
  have notLast : cut ≠ 1 := by
    rintro rfl
    exact finish.ne exactRadius
  have interior : Inside cut :=
    ⟨lt_of_le_of_ne cut.property.1 (fun h => notFirst (Subtype.ext h.symm)),
      lt_of_le_of_ne cut.property.2 (fun h => notLast (Subtype.ext h))⟩
  refine ⟨cut,interior,⟨H.symm (arc cut),by rw [Metric.mem_sphere]; exact exactRadius,
    H.apply_symm_apply _⟩,?_⟩
  intro t later
  have below : radius t < r := by
    by_contra! high
    have beforeOne : t ≤ 1 := t.property.2
    have reached := intermediate_value_Icc' beforeOne continuous.continuousOn ⟨finish.le,high⟩
    obtain ⟨s,placed,radiusRead⟩ := reached
    have order : s ≤ cut := last (show s ∈ contacts from radiusRead)
    exact (later.trans_le placed.1).not_ge order
  exact ⟨H.symm (arc t),by rw [Metric.mem_ball]; exact below,H.apply_symm_apply _⟩

end PlanarHom.MultiGraph
