module

public import SymPlGH.Core.Finite.FinitePowerSums

/-!
# Collision-aware finite power moments

The conjugate-signature interpolation in a group-copy calculus
selects one nonzero product at each marked configuration. Different
configurations may give the same product. Grouping by that exact
product preserves both every positive power moment and the desired
conjugated value; a Vandermonde inverse then recovers the grouped
weights. This is a semantic finite-sum theorem. The gadget printer,
fixed-field arithmetic and query cost are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Matrix Classical

universe u v

variable {K : Type u} [Field K]
variable {Ω : Type v} [Fintype Ω]

/-- The distinct, collision-identified products of the marked
configurations. -/
noncomputable def momentNodeSet (node : Ω → K) : Finset K :=
  by classical exact Finset.univ.image node

/-- The total coefficient attached to one exact product value. -/
noncomputable def momentFiberWeight
    (node : Ω → K) (weight : Ω → K) (value : K) : K :=
  by
    classical
    exact ∑ configuration ∈ Finset.univ.filter
      (fun configuration => node configuration = value),
      weight configuration

/-- A positive power moment ignores marked configurations that
select a zero product. -/
theorem positiveMoment_eq_nonzero_filter
    (node : Ω → K) (weight : Ω → K) (k : ℕ) :
    (∑ configuration : Ω,
      weight configuration * node configuration ^ (k + 1)) =
    ∑ configuration ∈ Finset.univ.filter
        (fun configuration => node configuration ≠ 0),
      weight configuration * node configuration ^ (k + 1) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro configuration _
  by_cases h : node configuration = 0
  · simp [h]
  · simp [h]

/-- Regroup any scalar readout by exact product values, even when
multiple configurations collide at a node. -/
theorem sum_momentFiberWeight_mul
    (node : Ω → K) (weight : Ω → K) (readout : K → K) :
    (∑ value ∈ momentNodeSet node,
      momentFiberWeight node weight value * readout value) =
    ∑ configuration : Ω,
      weight configuration * readout (node configuration) := by
  classical
  calc
    (∑ value ∈ momentNodeSet node,
        momentFiberWeight node weight value * readout value) =
      ∑ value ∈ momentNodeSet node,
        ∑ configuration ∈ Finset.univ.filter
            (fun configuration => node configuration = value),
          weight configuration * readout (node configuration) := by
            apply Finset.sum_congr rfl
            intro value _
            rw [momentFiberWeight, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro configuration hconfiguration
            rw [(Finset.mem_filter.mp hconfiguration).2]
    _ = ∑ configuration : Ω,
          weight configuration * readout (node configuration) := by
        exact Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ) (t := momentNodeSet node)
          (g := node)
          (fun configuration _ => by
            change node configuration ∈ Finset.univ.image node
            exact Finset.mem_image_of_mem node
              (Finset.mem_univ configuration))
          (fun configuration =>
            weight configuration * readout (node configuration))

end SymPlGH.Core
