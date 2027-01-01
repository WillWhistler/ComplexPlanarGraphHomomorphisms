module

public import SymPlGH.Problem.Original.OriginalEdgeCore
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Disjoint open corridors of the original edge cores

Each original compact centre arc receives an open neighbourhood
inside its available region. The widths can be shrunk so that the
actual core neighbourhoods are pairwise disjoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Metric

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))

/-- Pairwise disjoint corridors of all original edge cores, allowing
a prescribed open region around each one. -/
theorem exists_disjoint_edgeCoreCorridors [Finite E] (allowed : E → Set Plane)
    (openAllowed : ∀ e, IsOpen (allowed e))
    (coreAllowed : ∀ e, range (edgeCorePath C e) ⊆ allowed e) :
    ∃ corridor : E → Set Plane, (∀ e, IsOpen (corridor e)) ∧
      (∀ e, range (edgeCorePath C e) ⊆ corridor e ∧ corridor e ⊆ allowed e) ∧
      Pairwise (fun e f => Disjoint (corridor e) (corridor f)) := by
  let core (e : E) := range (edgeCorePath C e)
  let forbidden (e : E) := ⋃ f : {f : E // f ≠ e}, core f.val
  have coreCompact (e : E) : IsCompact (core e) := isCompact_range (edgeCorePath C e).continuous
  have forbiddenClosed (e : E) : IsClosed (forbidden e) :=
    (isCompact_iUnion (fun f : {f : E // f ≠ e} => coreCompact f.val)).isClosed
  have coreOff (e : E) : core e ⊆ (forbidden e)ᶜ := by
    intro x on bad
    obtain ⟨f,fCore⟩ := mem_iUnion.mp bad
    exact Set.disjoint_left.mp (edgeCorePath_pairwise_disjoint C f.prop.symm) on fCore
  have near (e : E) := (coreCompact e).exists_thickening_subset_open
    ((openAllowed e).inter (forbiddenClosed e).isOpen_compl) (subset_inter (coreAllowed e) (coreOff e))
  choose width positive narrow using near
  let corridor (e : E) := thickening (width e/3) (core e)
  have radius (e : E) : 0 < width e/3 := div_pos (positive e) (by norm_num)
  have wider (e : E) : corridor e ⊆ thickening (width e) (core e) :=
    thickening_mono (by have live := positive e; linarith) _
  refine ⟨corridor,fun _ => isOpen_thickening,fun e =>
      ⟨self_subset_thickening (radius e) _,fun _ near => (narrow e (wider e near)).1⟩,?_⟩
  have separated {e f : E} (different : e ≠ f) (small : width e ≤ width f) :
      Disjoint (corridor e) (corridor f) := by
    rw [Set.disjoint_left]
    intro x inE inF
    obtain ⟨y,yCore,yClose⟩ := mem_thickening_iff.mp inE
    obtain ⟨z,zCore,zClose⟩ := mem_thickening_iff.mp inF
    have large : dist y z < width f := by
      have triangle := dist_triangle y x z
      rw [dist_comm y x] at triangle
      linarith [positive f]
    have contradict : y ∈ thickening (width f) (core f) := mem_thickening_iff.mpr ⟨z,zCore,large⟩
    exact (narrow f contradict).2 (mem_iUnion.mpr ⟨⟨e,different⟩,yCore⟩)
  intro e f different
  rcases le_total (width e) (width f) with order | order
  · exact separated different order
  · exact (separated different.symm order).symm

end PlanarHom.MultiGraph.PlaneDrawing
