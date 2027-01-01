module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Fiber counts with a readout in another field

A finite sum of values depending only on a node can be regrouped by
distinct nodes. The node and readout types are independent; the
integer fiber count is cast into the readout semiring.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- Distinct values of a finite node map. -/
noncomputable def crossFieldNodeSet
    {Ω K : Type*} [Fintype Ω] (node : Ω → K) : Finset K :=
  Finset.univ.image node

/-- Cardinality of one exact node fiber. -/
noncomputable def crossFieldFiberCount
    {Ω K : Type*} [Fintype Ω] (node : Ω → K) (value : K) : ℕ :=
  (Finset.univ.filter fun configuration => node configuration = value).card

/-- Regroup a finite readout sum by exact nodes, allowing the node
and readout to live in different fields. -/
theorem sum_readout_eq_crossFieldFiberCount
    {Ω K L : Type*} [Fintype Ω] [DecidableEq Ω]
    [CommSemiring L]
    (node : Ω → K) (readout : K → L) :
    (∑ configuration : Ω, readout (node configuration)) =
      ∑ value ∈ crossFieldNodeSet node,
        (crossFieldFiberCount node value : L) * readout value := by
  classical
  symm
  calc
    (∑ value ∈ crossFieldNodeSet node,
        (crossFieldFiberCount node value : L) * readout value) =
      ∑ value ∈ crossFieldNodeSet node,
        ∑ configuration ∈
          (Finset.univ.filter fun configuration => node configuration = value),
          readout (node configuration) := by
            apply Finset.sum_congr rfl
            intro value _
            have hconstant :
                (∑ configuration ∈
                  (Finset.univ.filter fun configuration =>
                    node configuration = value),
                  readout (node configuration)) =
                  ∑ configuration ∈
                    (Finset.univ.filter fun configuration =>
                      node configuration = value), readout value := by
                apply Finset.sum_congr rfl
                intro configuration hmem
                rw [(Finset.mem_filter.mp hmem).2]
            rw [hconstant, Finset.sum_const, nsmul_eq_mul]
            rfl
    _ = ∑ configuration : Ω, readout (node configuration) := by
      exact Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := crossFieldNodeSet node)
        (g := node)
        (fun configuration _ => by
          change node configuration ∈ Finset.univ.image node
          exact Finset.mem_image_of_mem node
            (Finset.mem_univ configuration))
        (fun configuration => readout (node configuration))

end SymPlGH.Core
