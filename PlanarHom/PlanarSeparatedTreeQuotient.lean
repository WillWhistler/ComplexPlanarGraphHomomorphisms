module

public import PlanarHom.PlanarSeparatedTreeCollapse
public import PlanarHom.PlanarTreeSupportDisjoint

/-!
# Plane drawings after simultaneous tree contraction

An exact ambient collapse turns a quotient of a plane multigraph into a plane
drawing. The retained edges must avoid the collapsed supports in their open
interiors; this follows automatically when the supports are drawn rooted trees
and those edges are not among the tree edges.
-/

@[expose] public section

noncomputable section
open Set
namespace PlanarHom.MultiGraph

variable {V E W F ι : Type*} (G : MultiGraph V E)

/-- Relabel vertices through a quotient and retain selected edge occurrences. -/
def quotientGraph (q : V → W) (keep : F → E) : MultiGraph W F where
  src f := q (G.src (keep f))
  dst f := q (G.dst (keep f))

namespace PlaneDrawing

/-- The exact-fiber ambient map transports every retained edge to a plane
drawing on the quotient vertices. -/
def quotientBySeparatedCollapse [Fintype ι] [DecidableEq ι]
    {G : MultiGraph V E} (D : PlaneDrawing G)
    (S : ι → Set Plane)
    (C : SeparatedPlaneCollapse S Finset.univ)
    (q : V → W) (hq : Function.Surjective q)
    (keep : F → E) (hkeep : Function.Injective keep)
    (hpoint : ∀ v w, q v = q w ↔ v = w ∨
      ∃ i, D.point v ∈ S i ∧ D.point w ∈ S i)
    (havoid : ∀ f : F, ∀ t, Inside t → ∀ i, D.curve (keep f) t ∉ S i) :
    PlaneDrawing (G.quotientGraph q keep) := by
  classical
  let rep : W → V := fun w => Classical.choose (hq w)
  have hsection (w : W) : q (rep w) = w := Classical.choose_spec (hq w)
  have hfiber (v w : V) : C.map (D.point v) = C.map (D.point w) ↔ q v = q w := by
    rw [C.fibers, hpoint]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl (D.point_injective h)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
  refine {
    point := fun w => C.map (D.point (rep w))
    point_injective := ?_
    curve := fun f => C.map.comp (D.curve (keep f))
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · intro u v h
    exact (hsection u).symm.trans ((hfiber _ _).mp h) |>.trans (hsection v)
  · intro f
    change C.map (D.curve (keep f) 0) = C.map (D.point (rep (q (G.src (keep f)))))
    rw [D.curve_zero]
    exact (hfiber _ _).mpr (hsection _).symm
  · intro f
    change C.map (D.curve (keep f) 1) = C.map (D.point (rep (q (G.dst (keep f)))))
    rw [D.curve_one]
    exact (hfiber _ _).mpr (hsection _).symm
  · intro f g s t hs ht h
    rcases (C.fibers _ _).mp h with heq | ⟨i,_,hi,_⟩
    · obtain ⟨hfg,hst⟩ := D.interior_injective _ _ s t hs ht heq
      exact ⟨hkeep hfg,hst⟩
    · exact False.elim (havoid f s hs i hi)
  · intro f t ht v h
    rcases (C.fibers _ _).mp h with heq | ⟨i,_,hi,_⟩
    · exact D.interior_avoids _ t ht _ heq
    · exact havoid f t ht i hi

end PlaneDrawing

/-- A quotient along pairwise disjoint rooted drawn trees is planar. Every
retained edge is an original occurrence outside all of the tree edge lists. -/
theorem PolygonalDrawing.planar_quotient_of_separated_trees
    [Fintype ι] [DecidableEq ι] [Finite E]
    {G : MultiGraph V E} (D : PolygonalDrawing G)
    (root : ι → V) (edges : ι → List E)
    (horder : ∀ i, G.RootedInsertionOrder (root i) (edges i))
    (hdis : ∀ i j, i ≠ j →
      Disjoint (G.rootedEdgeVertexSet (root i) (edges i))
        (G.rootedEdgeVertexSet (root j) (edges j)))
    (q : V → W) (hq : Function.Surjective q)
    (keep : F → E) (hkeep : Function.Injective keep)
    (hpoint : ∀ v w, q v = q w ↔ v = w ∨
      ∃ i, D.drawing.point v ∈ D.drawing.drawnTreeSupport (root i) (edges i) ∧
        D.drawing.point w ∈ D.drawing.drawnTreeSupport (root i) (edges i))
    (hret : ∀ f i, keep f ∉ edges i) :
    (G.quotientGraph q keep).Planar := by
  have hdis' (i j : ι) (hij : i ≠ j) :
      Disjoint (D.drawing.drawnTreeSupport (root i) (edges i))
        (D.drawing.drawnTreeSupport (root j) (edges j)) :=
    D.drawing.drawnTreeSupport_disjoint_of_vertices
      (root i) (root j) (edges i) (edges j) (hdis i j hij)
  obtain ⟨C⟩ := D.exists_separatedTreeCollapse root edges horder hdis'
  have havoid (f : F) (t) (ht : Inside t) (i : ι) :
      D.drawing.curve (keep f) t ∉
        D.drawing.drawnTreeSupport (root i) (edges i) := by
    intro h
    simp only [PlaneDrawing.drawnTreeSupport, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion] at h
    rcases h with hroot | hedge
    · exact D.drawing.interior_avoids (keep f) t ht (root i) hroot
    · obtain ⟨e,he,hcurve⟩ := hedge
      have hne : keep f ≠ e := by
        intro hh
        exact hret f i (hh ▸ he)
      exact D.drawing.interior_notMem_other_range hne ht hcurve
  exact ⟨D.drawing.quotientBySeparatedCollapse
    (fun i => D.drawing.drawnTreeSupport (root i) (edges i))
    C q hq keep hkeep hpoint havoid⟩

end PlanarHom.MultiGraph
