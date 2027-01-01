module

public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph
public import SymPlGH.Hardness.Sorted.PlanarClassQuotient

/-!
# Pins on specified faces, and merging pins inside a face

A finite set `P` of vertices of a plane multigraph lies on specified faces when
each pin `p` is assigned a face `f p` and, for every face, a new vertex can be
placed in it and joined to all pins assigned to it, all at once without
crossings. This is the *face apex graph*. With a single face (`ι = Unit`) it says
that all pins lie on one face.

Merging a set `T` of pins face by face, by a star in the face followed by
contraction of the star, is the quotient that identifies all vertices of `T`
assigned to the same face; parallel edges are retained. It is plane
(Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E ι : Type}

/-- The face apex graph: one new vertex `inr j` for every face `j`, joined by one
new edge occurrence to every pin assigned to `j`. -/
def faceApexGraph (G : MultiGraph V E) (P : Finset V) (f : V → ι) :
    MultiGraph (V ⊕ ι) (E ⊕ P) where
  src := Sum.elim (fun e => .inl (G.src e)) (fun p => .inr (f p.1))
  dst := Sum.elim (fun e => .inl (G.dst e)) (fun p => .inl p.1)

/-- The apex graph of a single face: one new vertex joined to every pin. The pins
lie on one face exactly when it is plane. -/
def apexGraph (G : MultiGraph V E) (P : Finset V) : MultiGraph (V ⊕ Unit) (E ⊕ P) :=
  faceApexGraph G P fun _ => ()

open Classical in
/-- The vertex of the merged graph representing `v`: a vertex of `T` becomes the
merged vertex of its face, every other vertex is kept. -/
noncomputable def mergedVertex (T : Finset V) (f : V → ι) (v : V) : {v : V // v ∉ T} ⊕ ι :=
  if h : v ∈ T then .inr (f v) else .inl ⟨v, h⟩

/-- Merge the vertices of `T` face by face: all vertices of `T` assigned to one
face become a single vertex. Every edge occurrence is kept. -/
noncomputable def mergedGraph (G : MultiGraph V E) (T : Finset V) (f : V → ι) :
    MultiGraph ({v : V // v ∉ T} ⊕ ι) E where
  src e := mergedVertex T f (G.src e)
  dst e := mergedVertex T f (G.dst e)

theorem mergedVertex_of_mem {T : Finset V} (f : V → ι) {v : V} (h : v ∈ T) :
    mergedVertex T f v = .inr (f v) := by
  classical
  simp [mergedVertex, h]

theorem mergedVertex_of_not_mem {T : Finset V} (f : V → ι) {v : V} (h : v ∉ T) :
    mergedVertex T f v = .inl ⟨v, h⟩ := by
  classical
  simp [mergedVertex, h]

/-- Pins on faces stay on those faces for a subset of the pins. -/
theorem faceApexGraph_subset {G : MultiGraph V E} {P T : Finset V} (f : V → ι) (hTP : T ⊆ P)
    (h : (faceApexGraph G P f).IsPlane) : (faceApexGraph G T f).IsPlane := by
  refine h.of_injectiveGraphMap id (Sum.map id fun p => ⟨p.1, hTP p.2⟩) Function.injective_id
    ?_ (by rintro (e | p) <;> rfl) (by rintro (e | p) <;> rfl)
  rintro (a | a) (b | b) hab
  · simpa using hab
  · simp at hab
  · simp at hab
  · simp only [Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq] at hab
    exact congrArg Sum.inr (Subtype.ext hab)

/-- The original graph is a subgraph of its face apex graph. -/
theorem isPlane_of_faceApexGraph {G : MultiGraph V E} {P : Finset V} (f : V → ι)
    (h : (faceApexGraph G P f).IsPlane) : G.IsPlane :=
  h.of_injectiveGraphMap Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective
    (fun _ => rfl) (fun _ => rfl)

/-- The quotient map of the merge on the vertices of the face apex graph. -/
noncomputable def apexQuotient (T : Finset V) (f : V → ι) :
    V ⊕ ι → {v : V // v ∉ T} ⊕ ι :=
  Sum.elim (mergedVertex T f) Sum.inr

theorem apexQuotient_eq_iff (G : MultiGraph V E) (T : Finset V) (f : V → ι) (x y : V ⊕ ι) :
    apexQuotient T f x = apexQuotient T f y ↔
      Relation.EqvGen ((toPlanarHomGraph (faceApexGraph G T f)).SJoin
        (fun e => e.isRight)) x y := by
  classical
  have hstep : ∀ p : V, (hp : p ∈ T) → Relation.EqvGen ((toPlanarHomGraph
      (faceApexGraph G T f)).SJoin (fun e => e.isRight)) (.inr (f p)) (.inl p) :=
    fun p hp => Relation.EqvGen.rel _ _ ⟨.inr ⟨p, hp⟩, rfl, rfl, rfl⟩
  constructor
  · intro h
    rcases x with v | j <;> rcases y with w | k
    · by_cases hv : v ∈ T <;> by_cases hw : w ∈ T
      · simp only [apexQuotient, Sum.elim_inl, mergedVertex_of_mem f hv,
          mergedVertex_of_mem f hw, Sum.inr.injEq] at h
        exact ((hstep v hv).symm _ _).trans _ _ _ (h ▸ hstep w hw)
      · simp [apexQuotient, mergedVertex_of_mem f hv, mergedVertex_of_not_mem f hw] at h
      · simp [apexQuotient, mergedVertex_of_mem f hw, mergedVertex_of_not_mem f hv] at h
      · simp only [apexQuotient, Sum.elim_inl, mergedVertex_of_not_mem f hv,
          mergedVertex_of_not_mem f hw, Sum.inl.injEq, Subtype.mk.injEq] at h
        subst h
        exact Relation.EqvGen.refl _
    · by_cases hv : v ∈ T
      · simp only [apexQuotient, Sum.elim_inl, Sum.elim_inr, mergedVertex_of_mem f hv,
          Sum.inr.injEq] at h
        exact h ▸ (hstep v hv).symm _ _
      · simp [apexQuotient, mergedVertex_of_not_mem f hv] at h
    · by_cases hw : w ∈ T
      · simp only [apexQuotient, Sum.elim_inl, Sum.elim_inr, mergedVertex_of_mem f hw,
          Sum.inr.injEq] at h
        exact h ▸ hstep w hw
      · simp [apexQuotient, mergedVertex_of_not_mem f hw] at h
    · simp only [apexQuotient, Sum.elim_inr, Sum.inr.injEq] at h
      subst h
      exact Relation.EqvGen.refl _
  · intro h
    induction h with
    | rel x y hj =>
      obtain ⟨e, he, rfl, rfl⟩ := hj
      rcases e with e | p
      · simp at he
      · simp [toPlanarHomGraph, faceApexGraph, apexQuotient, mergedVertex_of_mem f p.2]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Merging pins inside their faces keeps a graph plane.** If the pins `P` lie on
the faces `f`, then identifying, for every face, the vertices of `T ⊆ P` assigned
to it gives a plane multigraph, with every edge occurrence retained. -/
theorem isPlane_mergedGraph [Fintype V] [Fintype E] [Fintype ι] {G : MultiGraph V E}
    {P T : Finset V} (f : V → ι) (hTP : T ⊆ P) (h : (faceApexGraph G P f).IsPlane) :
    (mergedGraph G T f).IsPlane := by
  classical
  have hT := toPlanarHomGraph_planar (faceApexGraph_subset f hTP h)
  have hsurj : Function.Surjective (apexQuotient T f) := by
    rintro (⟨v, hv⟩ | j)
    · exact ⟨.inl v, by simp [apexQuotient, mergedVertex_of_not_mem f hv]⟩
    · exact ⟨.inr j, rfl⟩
  have hq := PlanarHom.MultiGraph.planar_quotient_of_classes _
    (toPlanarHomGraph (faceApexGraph G T f)) hT (fun e => e.isRight) le_rfl
    (apexQuotient T f) hsurj (apexQuotient_eq_iff G T f) (Sum.inl : E → E ⊕ T)
    Sum.inl_injective (fun _ => by simp)
  exact fromPlanarHomGraph_isPlane hq

end SymPlGH.Paper.RealHadamard
