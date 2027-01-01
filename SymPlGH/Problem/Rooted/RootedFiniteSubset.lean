module

public import SymPlGH.Problem.Rooted.RootedAttachment

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Finite rooted colour restrictions

A finite set of permitted root colours is the sum of the corresponding
singleton rooted values. The identity is independent of connectedness
and holds over every commutative semiring.
-/

namespace PlanarHom.MultiGraph

open scoped BigOperators

variable {V E C R : Type*}
variable [Fintype V] [Fintype E] [Fintype C] [CommSemiring R]

/-- A root restriction to a finite set is the sum of the singleton restrictions. -/
theorem rootRestricted_finset
    (G : MultiGraph V E) (root : V)
    (M : Matrix C C R) (w : C → R)
    (selected : Finset C) :
    G.rootRestricted root M w (↑selected : Set C) =
      ∑ colour ∈ selected,
        G.rootRestricted root M w ({colour} : Set C) := by
  classical
  unfold rootRestricted
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases h : assignment root ∈ selected
  · simp [h]
  · simp [h]

end PlanarHom.MultiGraph

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- A finite rooted colour restriction of a public plane graph is
exactly the corresponding sum of its singleton rooted GH values. -/
theorem selectedRootedValue_eq_planarHomRootRestricted
    {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (selected : Finset (Fin q)) :
    (∑ colour ∈ selected,
      rootedValueAt P input root colour) =
      (input.val.toPlanarHomMixedCode.toMultiGraph
        (input.val.toPlanarHomMixedCode_valid
          (Classical.choose input.property))).rootRestricted
        root P.interaction.table (fun _ => 1)
        (↑selected : Set (Fin q)) := by
  classical
  rw [PlanarHom.MultiGraph.rootRestricted_finset]
  apply Finset.sum_congr rfl
  intro colour _
  exact rootedValueAt_eq_planarHomRootRestricted
    P input root colour

end SymPlGH.GHStatement
