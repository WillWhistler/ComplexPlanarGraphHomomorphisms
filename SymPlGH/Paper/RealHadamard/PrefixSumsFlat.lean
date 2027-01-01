module

public import SymPlGH.Paper.RealHadamard.PrefixSumsSheetPinned
public import SymPlGH.Paper.RealHadamard.PrefixSumsIsingProgram

/-!
# The one-sorted graph of a two-sorted input

The flat code of a plane two-sorted input (left vertices first) is a plane graph code
(`flatPlane`): a drawing passes along the relabelling of the vertices (`IsPlane.relabel`).
Ising sums and degrees are the same on the bipartite multigraph of the two shores and on the
flat graph (`unaryIsingSum_flat`, `degree_flat`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses
open scoped BigOperators

/-! ### Relabelling -/

section Relabel

variable {V V' E E' : Type} (G : MultiGraph V E) (G' : MultiGraph V' E') (eV : V' ≃ V) (eE : E' ≃ E)
  (hs : ∀ e, G.src (eE e) = eV (G'.src e)) (hd : ∀ e, G.dst (eE e) = eV (G'.dst e))

include hs hd in
/-- A drawing passes along a relabelling of the vertices and the edges. -/
theorem IsPlane.relabel (h : G.IsPlane) : G'.IsPlane := by
  obtain ⟨d⟩ := h
  exact ⟨{
    point := d.point ∘ eV
    point_injective := d.point_injective.comp eV.injective
    curve := d.curve ∘ eE
    curve_zero := fun e => by simp [d.curve_zero, hs]
    curve_one := fun e => by simp [d.curve_one, hd]
    interior_injective := fun e f s t hs' ht h => by
      obtain ⟨h1, h2⟩ := d.interior_injective (eE e) (eE f) s t hs' ht h
      exact ⟨eE.injective h1, h2⟩
    interior_avoids := fun e t ht v => d.interior_avoids (eE e) t ht (eV v) }⟩

include hs hd in
theorem degree_relabel [Fintype E] [Fintype E'] (v : V') : G.degree (eV v) = G'.degree v := by
  classical
  have hs' : ∀ e, G'.src (eE.symm e) = eV.symm (G.src e) := fun e => by
    rw [Equiv.eq_symm_apply, ← hs, Equiv.apply_symm_apply]
  have hd' : ∀ e, G'.dst (eE.symm e) = eV.symm (G.dst e) := fun e => by
    rw [Equiv.eq_symm_apply, ← hd, Equiv.apply_symm_apply]
  unfold MultiGraph.degree
  congr 1
  · refine Finset.card_bij' (fun e _ => eE.symm e) (fun e _ => eE e) ?_ ?_ ?_ ?_ <;>
      intro e he <;> simp_all [Finset.mem_filter]
  · refine Finset.card_bij' (fun e _ => eE.symm e) (fun e _ => eE e) ?_ ?_ ?_ ?_ <;>
      intro e he <;> simp_all [Finset.mem_filter]

include hs hd in
theorem unaryIsingSum_relabel {K : Type} [Field K] [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] [DecidableEq E] [DecidableEq E'] (κ : K) (w : V → Fin 2 → K) :
    unaryIsingSum G κ w = unaryIsingSum G' κ (fun v => w (eV v)) := by
  unfold unaryIsingSum
  refine Fintype.sum_equiv (Equiv.arrowCongr eV (Equiv.refl _)).symm _ _ fun t => ?_
  simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, id_eq, Equiv.symm_symm]
  congr 1
  · exact (Fintype.prod_equiv eV _ _ fun v => by simp).symm
  · refine (Fintype.prod_equiv eE _ _ fun e => ?_).symm
    simp [hs, hd]

end Relabel

/-! ### The flat graph -/

variable (g : PlaneInput)

/-- The relabelling of the flat vertices as the vertices of the two shores. -/
abbrev flatVertexEquiv : Fin (g.val.leftVertices + g.val.rightVertices) ≃
    Fin g.val.leftVertices ⊕ Fin g.val.rightVertices := finSumFinEquiv.symm

/-- The relabelling of the flat edges. -/
abbrev flatEdgeEquiv : Fin (flatCode g.val).edges.length ≃ Fin g.val.edges.length :=
  finCongr (flatCode_edges_length g.val)

theorem flat_src (e : Fin (flatCode g.val).edges.length) :
    (sideGraph (edgeLeft g) (edgeRight g)).src (flatEdgeEquiv g e) =
      flatVertexEquiv g (((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))).src e) := by
  rw [flatCode_src (Classical.choose g.property), flatVertexEquiv, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem flat_dst (e : Fin (flatCode g.val).edges.length) :
    (sideGraph (edgeLeft g) (edgeRight g)).dst (flatEdgeEquiv g e) =
      flatVertexEquiv g (((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))).dst e) := by
  rw [flatCode_dst (Classical.choose g.property), flatVertexEquiv, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The flat code of a plane two-sorted input, as a plane graph code. -/
def flatPlane : PlaneGraphInput :=
  ⟨flatCode g.val, flatCode_valid (Classical.choose g.property), IsPlane.relabel
    (sideGraph (edgeLeft g) (edgeRight g)) _ (flatVertexEquiv g) (flatEdgeEquiv g) (flat_src g) (flat_dst g)
    (by
      obtain ⟨h, hp⟩ := g.property
      exact hp)⟩

theorem degree_flat (v : Fin (g.val.leftVertices + g.val.rightVertices)) :
    (sideGraph (edgeLeft g) (edgeRight g)).degree (flatVertexEquiv g v) =
      ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))).degree v :=
  degree_relabel _ _ _ _ (flat_src g) (flat_dst g) v

theorem unaryIsingSum_flat {K : Type} [Field K] (κ : K)
    (w : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices → Fin 2 → K) :
    unaryIsingSum (sideGraph (edgeLeft g) (edgeRight g)) κ w =
      unaryIsingSum ((flatCode g.val).toGraph (flatCode_valid (Classical.choose g.property))) κ
        (fun v => w (flatVertexEquiv g v)) :=
  unaryIsingSum_relabel _ _ _ _ (flat_src g) (flat_dst g) κ w

end SymPlGH.Paper.RealHadamard
