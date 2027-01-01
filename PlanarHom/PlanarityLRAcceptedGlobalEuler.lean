module

public import PlanarHom.PlanarityLRGlobalEulerIsolates

/-!
# Euler count for an accepting LR computation

The computed rotation has the planar Euler count whenever the aligned LR
solver accepts a valid mixed code. The input is not assumed planar. Isolated
vertices contribute one correction each, and the empty graph is included.
-/

@[expose] public section

noncomputable section

open Classical
open scoped BigOperators

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph PlanarityLRDirect FinitePermutationCycles
open PlanarityLRConstraints

/-- Every accepting component, including an isolated vertex, has the
componentwise planar Euler count for the computed rotation. -/
theorem accepted_component_euler_with_isolate
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true) (r : Root g) :
    Nat.card (ComponentVertex g r.val.val) +
      count (componentFace g hg r.val.val
        (directRotationRows g hg (decideAligned g).2)) +
      (if IsEmpty (ComponentEdge g r.val.val) then 1 else 0) =
        Nat.card (ComponentEdge g r.val.val) + 2 := by
  by_cases he : IsEmpty (ComponentEdge g r.val.val)
  · letI := he
    letI : Nonempty (ComponentVertex g r.val.val) :=
      ⟨⟨r.val, componentRoot_eq_self g r.val.isLt r.property⟩⟩
    have hv := vertex_card_one_of_connected_empty
      (componentGraph g hg r.val.val)
      (componentGraph_connected g hg r.val r.property)
    have hE : Nat.card (ComponentEdge g r.val.val) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [ite_eq_left he, hv, hE, count_empty]
  · have hn : Nonempty (ComponentEdge g r.val.val) := by
      by_contra h
      exact he ⟨fun e => h ⟨e⟩⟩
    letI := hn
    rw [ite_eq_right he, add_zero]
    exact component_euler_of_accepts g hg haccept
      r.val r.property

/-- Acceptance alone, together with endpoint and label validity, gives
the global planar Euler count of the computed rotation. No drawing or
planarity certificate is used. -/
theorem accepted_global_euler_with_isolates
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true) :
    g.vertices +
      count (globalRowFace g hg
        (directRotationRows g hg (decideAligned g).2)) +
      Fintype.card {v : Fin g.vertices //
        (g.toMultiGraph hg).selectedDegree Finset.univ v = 0} =
      g.edges.length +
        2 * (g.toMultiGraph hg).componentCount Finset.univ := by
  have hs := Finset.sum_congr rfl
    (fun r (_ : r ∈ (Finset.univ : Finset (Root g))) =>
      accepted_component_euler_with_isolate g hg haccept r)
  have hv := vertices_eq_sum_components g
  have he := edges_eq_sum_components g hg
  have hc := componentCount_eq_roots g hg
  have hf := face_count_eq_sum_components g hg
    (directRotationRows g hg (decideAligned g).2)
  have hi := isolated_card_eq_sum_roots g hg
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hs
  omega

end PlanarHom.PlanarityLRRealization
