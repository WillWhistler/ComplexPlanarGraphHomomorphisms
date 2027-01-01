module

public import SymPlGH.Problem.NativeSeam.NativeSeamGlue
public import PlanarHom.IncidenceEmbedding

/-!
# Local drawings induced by a sewn drawing

If each piece uses any given seam at most once, it is an
incidence subgraph of the full sewing. A plane drawing then
restricts to a compatible family of drawings of the pieces.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
variable (A : NativeSeamGraph P Port Wire)

/-- The vertex map of each coupon is injective. -/
theorem vertex_injective (distinct : ∀ c, Function.Injective (A.seam c)) (c : C) :
    Function.Injective (A.vertex c) := by
  have privateInj : Function.Injective (Sigma.mk c : A.Private c → ((c : C) × A.Private c)) := by
    intro u v read
    exact eq_of_heq (Sigma.mk.inj_iff.mp read).2
  change Function.Injective ((Sum.map (A.seam c) (Sigma.mk c : A.Private c → ((c : C) × A.Private c))) ∘
    ⇑(SymPlGH.orderedPortVertexEquiv (A.ports c)).symm)
  exact ((distinct c).sumMap privateInj).comp (SymPlGH.orderedPortVertexEquiv (A.ports c)).symm.injective

/-- The embedding of a piece into the seam graph. -/
def pieceEmbedding (distinct : ∀ c, Function.Injective (A.seam c)) (c : C) :
    IncidenceEmbedding (A.localGraph c) A.graph where
  vertex := ⟨A.vertex c,A.vertex_injective distinct c⟩
  edge := ⟨Sigma.mk c,fun _ _ read => eq_of_heq (Sigma.mk.inj_iff.mp read).2⟩
  src_eq _ := rfl
  dst_eq _ := rfl

/-- Restrict the exact global drawing to one incidence subgraph
per original piece, with all contacts and interiors certified. -/
def restrictDrawing (distinct : ∀ c, Function.Injective (A.seam c))
    (D : PlaneDrawing A.graph) : A.CompatibleDrawings where
  piece c := D.pullback (A.pieceEmbedding distinct c)
  vertex_contact _ _ _ _ := D.point_injective.eq_iff
  interiors_disjoint := by
    intro c d separate e f s t hs ht same
    obtain ⟨equality,_⟩ := D.interior_injective ⟨c,e⟩ ⟨d,f⟩ s t hs ht same
    exact separate (congrArg Sigma.fst equality)
  interiors_avoid_vertices := by
    intro c d _ e t inside v
    exact D.interior_avoids ⟨c,e⟩ t inside (A.vertex d v)

end SymPlGH.TwoSorted.NativeSeamGraph
