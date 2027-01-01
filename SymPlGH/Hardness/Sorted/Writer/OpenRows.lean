module

public import SymPlGH.Hardness.Sorted.Writer.Graph
public import SymPlGH.Source.VertexRows

/-!
# The vertex rows of the computed rotation

The computed LR rotation of a graph (`rotOf`) is given by one row of darts
per vertex in rotation order (`directRotationRows`); numbered, these rows
are vertex rows of the rotation (`vertexRows_rotOf`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Source.Rows
open PlanarHom.Complexity PlanarHom.RadialPotts.Assembly SymPlGH.Medial
open PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRConstraints
open scoped Classical

variable (g : MixedCode) {b : ℕ} (hg : g.Valid b 0)

/-- The rows of the computed rotation, numbered. -/
def rowsOf : List (List (Fin (2 * g.edges.length))) :=
  (List.finRange g.vertices).map fun v =>
    ((directRotationRows g hg (decideAligned g).2).row v).map (dartIndexEquiv g.edges.length)

/-- **The rows of the computed rotation are vertex rows.** -/
theorem vertexRows_rotOf : VertexRows (rotOf g hg) (rowsOf g hg) := by
  set R := directRotationRows g hg (decideAligned g).2 with hR
  have hrot : ∀ a, rotOf g hg (dartIndexEquiv _ a) = dartIndexEquiv _ (R.rotation a) := by
    intro a
    simp [rotOf, computedRotation, Equiv.permCongr_apply, hR]
  refine ⟨?_, ?_, ?_⟩
  · rw [rowsOf, List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact (R.nodup v).map (dartIndexEquiv _).injective
    · rw [List.pairwise_map]
      refine (List.nodup_finRange _).pairwise_of_forall_ne fun v _ w _ hvw => ?_
      refine List.disjoint_left.mpr fun {d} hv hw => hvw ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a', ha', h⟩ := List.mem_map.mp hw
      have := (dartIndexEquiv _).injective h
      rw [this] at ha'
      exact ((R.mem v a).mp ha).symm.trans ((R.mem w a).mp ha')
  · intro d
    obtain ⟨a, rfl⟩ := (dartIndexEquiv g.edges.length).surjective d
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨((g.toMultiGraph hg).dartPair a).1,
      List.mem_finRange _, rfl⟩, List.mem_map_of_mem ((R.mem _ a).mpr rfl)⟩
  · intro r hr x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [map_formPerm_apply _ (dartIndexEquiv _).injective _ (R.nodup v) ha, hrot,
      RotationRows.rotation_apply, (R.mem v a).mp ha]

end SymPlGH.Hardness.Sorted.Writer
