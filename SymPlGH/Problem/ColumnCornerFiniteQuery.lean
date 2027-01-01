module

public import SymPlGH.Problem.ColumnCornerCodePlane
public import PlanarHom.FisherExpansionMachines
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.FixedPowerMachines
public import PlanarHom.MaterializedFieldListMachines

/-!
# Finite queries to the corner-projector language

A source graph uses one binary label, with every edge directed from
the first shore to the second. The emitted graph uses two labels and
preserves all original unary occurrences. One fixed-field division
removes the scalar contribution of the inserted projectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

/-- The occurrence ordering records which endpoint is on the row
shore. The cut is a proof-side witness and carries no input bits. -/
def RowOriented (g : MixedCode) : Prop :=
  ∃ cut : ℕ, cut ≤ g.vertices ∧ ∀ edge ∈ g.edges, edge.1 < cut ∧ cut ≤ edge.2.1

/-- The code is planar valid and connected. -/
def ConnectedCornerValid (u : ℕ) (g : MixedCode) : Prop :=
  g.PlanarValid 1 u ∧ (PlanarHom.GraphComponentCode.support g).Connected ∧
    0 < g.edges.length ∧ RowOriented g

/-- The costed writer needs only the occurrence word. The supplied
orientation proof yields its actual geometric plane certificate. -/
theorem addCornerArcs_planarValid_of_oriented (g : MixedCode) {u : ℕ}
    (legal : ConnectedCornerValid u g) :
    (addCornerArcs g).PlanarValid 2 u := by
  obtain ⟨plane, connected, edgeful, cut, leVertices, shore⟩ := legal
  let cast : Fin g.vertices ≃ Fin (cut + (g.vertices - cut)) :=
    finCongr (Nat.add_sub_of_le leVertices).symm
  let index := cast.trans finSumFinEquiv.symm
  let rowOf (e : Fin g.edges.length) : Fin cut :=
    ⟨(g.edges.get e).1, (shore _ (List.get_mem ..)).1⟩
  let columnOf (e : Fin g.edges.length) : Fin (g.vertices - cut) :=
    ⟨(g.edges.get e).2.1 - cut, by
      have lower := (shore _ (List.get_mem g.edges e)).2
      have upper := (plane.1.1 _ (List.get_mem g.edges e)).2.1
      omega⟩
  apply addCornerArcs_planarValid g plane connected edgeful index rowOf columnOf
  · intro e
    apply finSumFinEquiv.injective
    change finSumFinEquiv (finSumFinEquiv.symm (cast ((g.toMultiGraph plane.1).src e))) = _
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    rfl
  · intro e
    apply finSumFinEquiv.injective
    change finSumFinEquiv (finSumFinEquiv.symm (cast ((g.toMultiGraph plane.1).dst e))) = _
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    apply Fin.ext
    change (g.edges.get e).2.1 = cut + ((g.edges.get e).2.1 - cut)
    have lower := (shore _ (List.get_mem g.edges e)).2
    omega

end SymPlGH.TwoSorted.ColumnCorners
