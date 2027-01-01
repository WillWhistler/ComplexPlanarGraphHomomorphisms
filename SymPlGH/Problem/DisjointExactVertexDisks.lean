module

public import SymPlGH.Problem.VertexDiskCurveContacts

/-!
# Disjoint exact vertex disks in the supplied neighbourhoods
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set

variable {V E : Type} {G : MultiGraph V E}

/-- All vertex disks can be chosen simultaneously with disjoint closed
supports, in arbitrarily small prescribed open neighbourhoods. -/
theorem exists_disjoint_exactDrawingVertexDisks [Finite V] [Finite E] (D : PlaneDrawing G)
    (allowed : V → Set Plane) (openAllowed : ∀ v, IsOpen (allowed v))
    (inAllowed : ∀ v, D.point v ∈ allowed v) :
    ∃ C : ∀ v : V, ExactDrawingVertexDisk D v (allowed v),
      Pairwise (fun v w => Disjoint (C v).disk (C w).disk) := by
  obtain ⟨neighbourhood,openNear,disjoint⟩ := (Set.finite_range D.point).t2_separation
  let W (v : V) := allowed v ∩ neighbourhood (D.point v)
  have existsDisk (v : V) : Nonempty (ExactDrawingVertexDisk D v (W v)) :=
    D.exists_exactDrawingVertexDisk v ((openAllowed v).inter (openNear (D.point v)).2)
      ⟨inAllowed v,(openNear (D.point v)).1⟩
  let C (v : V) := Classical.choice (existsDisk v)
  let C' (v : V) : ExactDrawingVertexDisk D v (allowed v) :=
    {(C v) with in_neighbourhood := (C v).in_neighbourhood.trans inter_subset_left}
  refine ⟨C',fun v w different => ?_⟩
  exact (disjoint (mem_range_self v) (mem_range_self w) (D.point_injective.ne different)).mono
    ((C v).in_neighbourhood.trans inter_subset_right)
    ((C w).in_neighbourhood.trans inter_subset_right)

end PlanarHom.MultiGraph.PlaneDrawing
