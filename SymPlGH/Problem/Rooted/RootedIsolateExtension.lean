module

public import SymPlGH.Problem.WeightedRootedAttachment
public import PlanarHom.PlaneDrawingFiniteDisjointUnion
public import PlanarHom.PlaneDrawingEdgeless
public import PlanarHom.PlanarStretchDegree

/-!
# Adjoin isolated private sites to a rooted graph

The root and every original incidence stay fixed. The isolated sites
have zero degree and contribute the product of their scalar weight sums.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.RootedGraph

open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {W E Z : Type} (G : RootedGraph W E)

/-- The inclusion of the vertices of a rooted graph into the graph with isolated sites added. -/
def keepRootedVertex : PUnit.{1} ⊕ W → PUnit.{1} ⊕ (W ⊕ Z) :=
  Sum.map id Sum.inl

/-- The rooted graph with the isolated private sites `Z` added. -/
def addIsolated : RootedGraph (W ⊕ Z) E :=
  ⟨keepRootedVertex ∘ G.src,keepRootedVertex ∘ G.dst⟩

/-- Adding isolated vertices keeps the degrees of the old vertices. -/
@[simp] theorem addIsolated_degree_old [Fintype E] (v : PUnit.{1} ⊕ W) :
    (G.addIsolated (Z := Z)).degree (keepRootedVertex v) = G.degree v := by
  have injective : Function.Injective (@keepRootedVertex W Z) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  unfold MultiGraph.degree
  congr 1 <;> apply congrArg Finset.card <;> ext e <;>
    simp [addIsolated,Function.comp_apply,injective.eq_iff]

/-- Added isolated vertices have degree zero. -/
@[simp] theorem addIsolated_degree_new [Fintype E] (v : Z) :
    (G.addIsolated (Z := Z)).degree (.inr (.inr v)) = 0 := by
  have misses (a : PUnit.{1} ⊕ W) : keepRootedVertex a ≠ Sum.inr (Sum.inr v) := by
    cases a <;> simp [keepRootedVertex]
  simp [MultiGraph.degree,addIsolated,Function.comp_apply,misses]

/-- Adjoin a finite collection of isolated private vertices in the plane. -/
theorem addIsolated_planar [Finite W] [Finite E] [Finite Z] (plane : G.Planar) :
    (G.addIsolated (Z := Z)).Planar := by
  let verts : Bool → Type := fun b => if b then Z else PUnit.{1} ⊕ W
  let edges : Bool → Type := fun b => if b then Empty else E
  let family (b : Bool) : MultiGraph (verts b) (edges b) := by
    cases b
    · exact G
    · exact ⟨Empty.elim,Empty.elim⟩
  have familyPlane (b : Bool) : (family b).Planar := by
    cases b
    · exact plane
    · let _ : Finite (verts true) := by change Finite Z; infer_instance
      let _ : IsEmpty (edges true) := by change IsEmpty Empty; infer_instance
      exact MultiGraph.planar_of_isEmpty_edges (family true)
  let vertices : (Σ b, verts b) ≃ PUnit.{1} ⊕ (W ⊕ Z) :=
    { toFun := fun v => match v with
        | ⟨false,u⟩ => keepRootedVertex u
        | ⟨true,u⟩ => .inr (.inr u)
      invFun := fun v => match v with
        | .inl u => ⟨false,.inl u⟩
        | .inr (.inl u) => ⟨false,.inr u⟩
        | .inr (.inr u) => ⟨true,u⟩
      left_inv := by rintro ⟨(_ | _),u⟩; cases u <;> rfl; rfl
      right_inv := by rintro (u | u | u) <;> rfl }
  let occurrences : (Σ b, edges b) ≃ E :=
    { toFun := fun e => match e with
        | ⟨false,e⟩ => e
        | ⟨true,e⟩ => Empty.elim e
      invFun := fun e => ⟨false,e⟩
      left_inv := by rintro ⟨(_ | _),e⟩; rfl; exact e.elim
      right_inv := fun _ => rfl }
  let rename : IncidenceEquiv (finiteDisjointUnion family) (G.addIsolated (Z := Z)) :=
    ⟨vertices,occurrences,by rintro ⟨(_ | _),e⟩; rfl; exact e.elim,
      by rintro ⟨(_ | _),e⟩; rfl; exact e.elim⟩
  have vFinite (b : Bool) : Finite (verts b) := by
    cases b
    · change Finite (PUnit.{1} ⊕ W)
      infer_instance
    · change Finite Z
      infer_instance
  have eFinite (b : Bool) : Finite (edges b) := by
    cases b
    · exact inferInstanceAs (Finite E)
    · exact inferInstanceAs (Finite Empty)
  exact rename.planar_iff.mp (finiteDisjointUnion_planar vFinite eFinite family familyPlane)

end PlanarHom.RootedGraph

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {W E Z C K : Type} [Fintype W] [Fintype E] [Fintype Z] [Fintype C] [CommSemiring K]

end SymPlGH
