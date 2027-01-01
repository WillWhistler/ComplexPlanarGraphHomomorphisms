module

public import SymPlGH.Problem.BasedRimCayley
public import SymPlGH.Problem.Body.BodyContourOriginalRibbon
public import SymPlGH.Problem.FirstRetainedCap
public import SymPlGH.Problem.Measured.MeasuredForestContour

/-!
# Read the measured tree word and its exact retained lead names

Choose the root gap before an original exterior lead when one
is present. Tree grafts preserve this first port. The cap schedule
uses the same contour, with each retained occurrence renamed once.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BasedRimWord

open Set unitInterval

variable {A B : Type*} {point : A → Plane} {common rim : Set Plane} {base : Plane} {word : List A}

/-- Rename addresses on the same measured contour. Every time and
every physical point retains its original read. -/
def mapNames (W : BasedRimWord point common rim base word) (name : A → B) (location : B → Plane)
    (atSamePoint : ∀ a ∈ word, location (name a) = point a) :
    BasedRimWord location common rim base (word.map name) := by
  let index (i : Fin (word.map name).length) : Fin word.length :=
    i.cast (List.length_map name)
  refine ⟨W.path,W.simple,W.boundary,W.time ∘ index,fun _ _ prior => W.order prior,
    fun i => W.inside (index i),?_,?_⟩
  · intro i
    change W.path (W.time (index i)) = location ((word.map name).get i)
    rw [W.read]
    change point (word.get (index i)) = location ((word.map name)[i.val])
    rw [List.getElem_map]
    exact (atSamePoint _ (List.get_mem word (index i))).symm
  · rw [W.exactPorts]
    apply Subset.antisymm
    · rintro _ ⟨a,live,rfl⟩
      exact ⟨name a,List.mem_map_of_mem live,(atSamePoint a live)⟩
    · rintro _ ⟨b,live,rfl⟩
      obtain ⟨a,member,rfl⟩ := List.mem_map.mp live
      exact ⟨a,member,(atSamePoint a member).symm⟩

end PlanarHom.MultiGraph.BasedRimWord

namespace PlanarHom.MultiGraph.BodyContour

open Set unitInterval Kasteleyn PlaneDrawing SymPlGH.Source CirclePoleChart RadialPottsAssemblyGeometry

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable [DecidableEq E] [DecidableEq B] {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

private abbrev Departing (v : V) := {a : Dart E // (G.dartPair a).1 = v}

private def capOf (v : V) (a : Departing (G := G) v) : C(I,Plane) := (S a.val.1).capArc a.val.2

end PlanarHom.MultiGraph.BodyContour
