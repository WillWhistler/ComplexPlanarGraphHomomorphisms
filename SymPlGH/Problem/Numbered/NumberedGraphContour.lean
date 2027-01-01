module

public import PlanarHom.PlanarityLRPlanarContourNecessity

/-!
# Noncrossing tree contours of finite plane multigraphs

Number the actual incidence graph without changing its endpoints or
coalescing parallel occurrences. This supplies the mixed-code
contour theorem with an unmarked single-label encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization PlanarHom.PlanarityLRDirect
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]

/-- Ordering all occurrences is enough to apply the computed contour
construction without placing restrictions on the edge weights. -/
def contourCode (G : MultiGraph V E) : MixedCode where
  vertices := Fintype.card V
  edges := List.ofFn fun i : Fin (Fintype.card E) =>
    let e := (Fintype.equivFin E).symm i
    ⟨(Fintype.equivFin V (G.src e)).val, (Fintype.equivFin V (G.dst e)).val, 0⟩
  unaries := []

/-- The contour code is valid. -/
theorem contourCode_valid (G : MultiGraph V E) : (contourCode G).Valid 1 0 := by
  constructor
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact ⟨Fin.isLt _,Fin.isLt _,Nat.zero_lt_one⟩
  · intro u hu
    exact (List.not_mem_nil hu).elim

/-- Every loop and parallel edge survives the numbering unchanged. -/
def contourCodeIncidence (G : MultiGraph V E) :
    IncidenceEquiv G ((contourCode G).toMultiGraph (contourCode_valid G)) where
  vertex := Fintype.equivFin V
  edge := (Fintype.equivFin E).trans (finCongr (by simp [contourCode]))
  src_eq e := by
    apply Fin.ext
    simp [MixedCode.toMultiGraph,contourCode]
    apply congrArg (fun x => (Fintype.equivFin V (G.src x)).val)
    apply (Fintype.equivFin E).symm_apply_eq.mpr
    rfl
  dst_eq e := by
    apply Fin.ext
    simp [MixedCode.toMultiGraph,contourCode]
    apply congrArg (fun x => (Fintype.equivFin V (G.dst x)).val)
    apply (Fintype.equivFin E).symm_apply_eq.mpr
    rfl

/-- The contour code of a planar multigraph is plane valid with one binary label and no ternary
    labels. -/
theorem contourCode_plane (G : MultiGraph V E) (plane : G.Planar) :
    (contourCode G).PlanarValid 1 0 :=
  ((contourCode G).planarValid_iff (contourCode_valid G)).mpr
    ((contourCodeIncidence G).planar_iff.mp plane)

end SymPlGH
