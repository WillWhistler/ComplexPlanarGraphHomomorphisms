module

public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary

/-!
# Induced restrictions to unions of components

A selected vertex set is the union of its connected components when
both ends of each occurrence have the same membership. Restriction
keeps a separate numbered edge for each selected occurrence, as well
as selected isolated vertices. Drawing coordinates and mark words
are inherited along the two shore embeddings.
-/

@[expose] public section

noncomputable section

open Classical

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian

/-- A vertex selection which neither cuts a component nor splits an
edge occurrence. -/
structure GraphCode.ClosedSelection (g : GraphCode) (valid : g.Valid) where
  vertices : Set (Fin g.leftVertices ⊕ Fin g.rightVertices)
  edgeClosed : ∀ e, (g.toGraph valid).src e ∈ vertices ↔ (g.toGraph valid).dst e ∈ vertices

namespace GraphCode.ClosedSelection

variable {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)

/-- The left vertices in the selection. -/
abbrev LeftVertex := {v : Fin g.leftVertices // Sum.inl v ∈ S.vertices}
/-- The right vertices in the selection. -/
abbrev RightVertex := {v : Fin g.rightVertices // Sum.inr v ∈ S.vertices}
/-- The edges whose source lies in the selection. -/
abbrev Edge := {e : Fin g.edges.length // (g.toGraph valid).src e ∈ S.vertices}

/-- A numbering of the selected left vertices. -/
def leftNumbering : Fin (Fintype.card S.LeftVertex) ≃ S.LeftVertex :=
  (Fintype.equivFin _).symm

/-- A numbering of the selected right vertices. -/
def rightNumbering : Fin (Fintype.card S.RightVertex) ≃ S.RightVertex :=
  (Fintype.equivFin _).symm

/-- A numbering of the selected edges. -/
def edgeNumbering : Fin (Fintype.card S.Edge) ≃ S.Edge := (Fintype.equivFin _).symm

def leftSite (e : S.Edge) : S.LeftVertex :=
  ⟨⟨(g.edges.get e.val).1, (valid e.val).1⟩, e.property⟩

def rightSite (e : S.Edge) : S.RightVertex :=
  ⟨⟨(g.edges.get e.val).2, (valid e.val).2⟩, (S.edgeClosed e.val).mp e.property⟩

/-- Compact the two shores and keep exactly the original selected
edge occurrences, with their endpoints in the compact numbering. -/
def code : GraphCode where
  leftVertices := Fintype.card S.LeftVertex
  rightVertices := Fintype.card S.RightVertex
  edges := List.ofFn (fun i =>
    let e := S.edgeNumbering i
    ((S.leftNumbering.symm (S.leftSite e)).val, (S.rightNumbering.symm (S.rightSite e)).val))

/-- The edges of the restricted code are the selected edges. -/
def edgeEquiv : Fin S.code.edges.length ≃ S.Edge :=
  (finCongr (by simp [code])).trans S.edgeNumbering

/-- Each restricted edge joins the renumbered endpoints of its original edge. -/
theorem edge_row (e : Fin S.code.edges.length) :
    S.code.edges.get e =
      ((S.leftNumbering.symm (S.leftSite (S.edgeEquiv e))).val,
       (S.rightNumbering.symm (S.rightSite (S.edgeEquiv e))).val) := by
  let row (i : Fin (Fintype.card S.Edge)) :=
    let a := S.edgeNumbering i
    ((S.leftNumbering.symm (S.leftSite a)).val, (S.rightNumbering.symm (S.rightSite a)).val)
  exact List.get_ofFn row e

/-- The shore restriction code is valid. -/
theorem code_valid : S.code.Valid := by
  intro e
  rw [S.edge_row e]
  exact ⟨Fin.isLt _, Fin.isLt _⟩

/-- The embedding of the vertices of the restricted code into the vertices of the original code. -/
def vertexLift : (Fin S.code.leftVertices ⊕ Fin S.code.rightVertices) ↪
    (Fin g.leftVertices ⊕ Fin g.rightVertices) where
  toFun := Sum.map (fun i => (S.leftNumbering i).val) (fun i => (S.rightNumbering i).val)
  inj' := ((Subtype.val_injective.comp S.leftNumbering.injective).sumMap
    (Subtype.val_injective.comp S.rightNumbering.injective))

/-- The embedding of the edges of the restricted code into the edges of the original code. -/
def edgeLift : Fin S.code.edges.length ↪ Fin g.edges.length :=
  S.edgeEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

/-- Restricted left vertices lift to their original numbers. -/
@[simp] theorem vertexLift_inl (v : Fin S.code.leftVertices) :
    S.vertexLift (.inl v) = .inl (S.leftNumbering v).val := rfl

/-- Restricted right vertices lift to their original numbers. -/
@[simp] theorem vertexLift_inr (v : Fin S.code.rightVertices) :
    S.vertexLift (.inr v) = .inr (S.rightNumbering v).val := rfl

/-- The lift of a restricted vertex lies in the selection. -/
theorem vertexLift_mem (v : Fin S.code.leftVertices ⊕ Fin S.code.rightVertices) :
    S.vertexLift v ∈ S.vertices := by
  cases v with
  | inl a => exact (S.leftNumbering a).property
  | inr b => exact (S.rightNumbering b).property

/-- Every selected vertex is the lift of a restricted vertex. -/
theorem exists_vertexLift {v : Fin g.leftVertices ⊕ Fin g.rightVertices} (hv : v ∈ S.vertices) :
    ∃ w, S.vertexLift w = v := by
  cases v with
  | inl a =>
    refine ⟨.inl (S.leftNumbering.symm ⟨a,hv⟩), ?_⟩
    change Sum.inl (S.leftNumbering (S.leftNumbering.symm ⟨a,hv⟩)).val = Sum.inl a
    rw [Equiv.apply_symm_apply]
  | inr b =>
    refine ⟨.inr (S.rightNumbering.symm ⟨b,hv⟩), ?_⟩
    change Sum.inr (S.rightNumbering (S.rightNumbering.symm ⟨b,hv⟩)).val = Sum.inr b
    rw [Equiv.apply_symm_apply]

/-- The lift of the source of a restricted edge is the source of its lifted edge. -/
theorem vertexLift_source (e : Fin S.code.edges.length) :
    S.vertexLift ((S.code.toGraph S.code_valid).src e) = (g.toGraph valid).src (S.edgeLift e) := by
  have number : (⟨(S.code.edges.get e).1, (S.code_valid e).1⟩ : Fin S.code.leftVertices) =
      S.leftNumbering.symm (S.leftSite (S.edgeEquiv e)) := Fin.ext (congrArg Prod.fst (S.edge_row e))
  let lift (i : Fin (Fintype.card S.LeftVertex)) :
      Fin g.leftVertices ⊕ Fin g.rightVertices := .inl (S.leftNumbering i).val
  refine (congrArg lift number).trans ?_
  change Sum.inl (S.leftNumbering (S.leftNumbering.symm (S.leftSite (S.edgeEquiv e)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The lift of the target of a restricted edge is the target of its lifted edge. -/
theorem vertexLift_target (e : Fin S.code.edges.length) :
    S.vertexLift ((S.code.toGraph S.code_valid).dst e) = (g.toGraph valid).dst (S.edgeLift e) := by
  have number : (⟨(S.code.edges.get e).2, (S.code_valid e).2⟩ : Fin S.code.rightVertices) =
      S.rightNumbering.symm (S.rightSite (S.edgeEquiv e)) := Fin.ext (congrArg Prod.snd (S.edge_row e))
  let lift (i : Fin (Fintype.card S.RightVertex)) :
      Fin g.leftVertices ⊕ Fin g.rightVertices := .inr (S.rightNumbering i).val
  refine (congrArg lift number).trans ?_
  change Sum.inr (S.rightNumbering (S.rightNumbering.symm (S.rightSite (S.edgeEquiv e)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Restrict the original plane drawing literally along the shore and
edge embeddings. -/
def restrictDrawing (d : PlanarHom.MultiGraph.PlaneDrawing (toPlanarHomGraph (g.toGraph valid))) :
    PlanarHom.MultiGraph.PlaneDrawing (toPlanarHomGraph (S.code.toGraph S.code_valid)) where
  point v := d.point (S.vertexLift v)
  point_injective := d.point_injective.comp S.vertexLift.injective
  curve e := d.curve (S.edgeLift e)
  curve_zero e := (d.curve_zero _).trans (congrArg d.point (S.vertexLift_source e).symm)
  curve_one e := (d.curve_one _).trans (congrArg d.point (S.vertexLift_target e).symm)
  interior_injective e f s t hs ht eq := by
    obtain ⟨edge, time⟩ := d.interior_injective _ _ s t hs ht eq
    exact ⟨S.edgeLift.injective edge, time⟩
  interior_avoids e t ht v := d.interior_avoids _ t ht (S.vertexLift v)

/-- The compact numbered graph with its inherited planarity proof. -/
def planeInput (plane : (g.toGraph valid).IsPlane) : PlaneInput :=
  ⟨S.code, S.code_valid, fromPlanarHomGraph_isPlane (G := toPlanarHomGraph (S.code.toGraph S.code_valid)) (by
    obtain ⟨d⟩ := toPlanarHomGraph_planar plane
    exact ⟨S.restrictDrawing d⟩)⟩

private theorem membership_along (u v : Fin g.leftVertices ⊕ Fin g.rightVertices)
    (walk : Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) u v) :
    u ∈ S.vertices ↔ v ∈ S.vertices := by
  induction walk with
  | rel a b edge =>
    obtain ⟨e, rfl, rfl⟩ := edge
    exact S.edgeClosed e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

/-- Every edge walk between retained vertices can be read in the
restricted graph. Closedness keeps the intermediate vertices. -/
theorem lift_reachability {u v : Fin S.code.leftVertices ⊕ Fin S.code.rightVertices}
    (walk : Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst)
      (S.vertexLift u) (S.vertexLift v)) :
    Relation.EqvGen (EndpointStep (S.code.toGraph S.code_valid).src (S.code.toGraph S.code_valid).dst) u v := by
  have read (a b : Fin g.leftVertices ⊕ Fin g.rightVertices)
      (w : Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) a b) :
      ∀ u v, S.vertexLift u = a → S.vertexLift v = b →
        Relation.EqvGen (EndpointStep (S.code.toGraph S.code_valid).src (S.code.toGraph S.code_valid).dst) u v := by
    induction w with
    | rel first last step =>
      intro u v su sv
      obtain ⟨e, h₁, h₂⟩ := step
      have kept : (g.toGraph valid).src e ∈ S.vertices := h₁ ▸ (su ▸ S.vertexLift_mem u)
      let i := S.edgeEquiv.symm ⟨e, kept⟩
      have hi : S.edgeLift i = e := by simp [i, edgeLift]
      apply Relation.EqvGen.rel
      exact ⟨i, S.vertexLift.injective ((S.vertexLift_source i).trans (hi ▸ (h₁.trans su.symm))),
        S.vertexLift.injective ((S.vertexLift_target i).trans (hi ▸ (h₂.trans sv.symm)))⟩
    | refl a =>
      intro u v hu hv
      rw [S.vertexLift.injective (hu.trans hv.symm)]
      exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
      intro u v hu hv
      exact .symm _ _ (ih v u hv hu)
    | trans a b c first _ ih₁ ih₂ =>
      intro u v hu hv
      have middle : b ∈ S.vertices := (S.membership_along a b first).mp (hu ▸ S.vertexLift_mem u)
      obtain ⟨w, hw⟩ := S.exists_vertexLift middle
      exact .trans _ _ _ (ih₁ u w hu hw) (ih₂ w v hw hv)
  exact read _ _ walk u v rfl rfl

end GraphCode.ClosedSelection

end SymPlGH.TwoSorted
