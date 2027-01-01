module

public import SymPlGH.Problem.NativeSeam.NativeSeamGraph

/-!
# Change the port names of a native sewing

The same local incidences may carry a different port indexing and
wire indexing. The assembled graph retains every edge occurrence,
and the two charts agree on the image of each local vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {C Wire OtherWire : Type}
    {Port OtherPort : C → Type}
    (A : NativeSeamGraph P Port Wire) (B : NativeSeamGraph P OtherPort OtherWire)
    (wire : Wire ≃ OtherWire) (port : ∀ c, Port c ≃ OtherPort c)
    (localEquiv : ∀ c, IncidenceEquiv (A.localGraph c) (B.localGraph c))
    (oldPort : ∀ c p, (localEquiv c).vertex (A.ports c p) = B.ports c (port c p))
    (oldWire : ∀ c p, wire (A.seam c p) = B.seam c (port c p))

def privateCongr (c : C) : A.Private c ≃ B.Private c :=
  (localEquiv c).vertex.subtypeEquiv (fun v => not_congr (by
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨port c p, (oldPort c p).symm⟩
    · rintro ⟨p,read⟩
      obtain ⟨q,rfl⟩ := (port c).surjective p
      exact ⟨q,(localEquiv c).vertex.injective ((oldPort c q).trans read)⟩))

def assemblyCongr : A.Vertex ≃ B.Vertex :=
  wire.sumCongr (Equiv.sigmaCongrRight (privateCongr A B port localEquiv oldPort))

include oldWire in
theorem assemblyCongr_at (c : C) (v : A.Local c) :
    assemblyCongr A B wire port localEquiv oldPort (A.vertex c v) = B.vertex c ((localEquiv c).vertex v) := by
  obtain ⟨pin | interior,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port,A.vertex_port,oldPort,B.vertex_port]
    exact congrArg Sum.inl (oldWire c pin)
  · rw [SymPlGH.orderedPortVertexEquiv_private,A.vertex_private]
    exact (B.vertex_private c (privateCongr A B port localEquiv oldPort c interior)).symm

/-- Transport the sewn graph by the exact local diagrams and matching
port names, even when the local port orders are different. -/
def incidenceCongr : IncidenceEquiv A.graph B.graph where
  vertex := assemblyCongr A B wire port localEquiv oldPort
  edge := Equiv.sigmaCongrRight (fun c => (localEquiv c).edge)
  src_eq := by
    rintro ⟨c,e⟩
    change B.vertex c ((B.localGraph c).src ((localEquiv c).edge e)) =
      assemblyCongr A B wire port localEquiv oldPort (A.vertex c ((A.localGraph c).src e))
    rw [(localEquiv c).src_eq]
    exact (assemblyCongr_at A B wire port localEquiv oldPort oldWire c _).symm
  dst_eq := by
    rintro ⟨c,e⟩
    change B.vertex c ((B.localGraph c).dst ((localEquiv c).edge e)) =
      assemblyCongr A B wire port localEquiv oldPort (A.vertex c ((A.localGraph c).dst e))
    rw [(localEquiv c).dst_eq]
    exact (assemblyCongr_at A B wire port localEquiv oldPort oldWire c _).symm

/-- Changing port names renames wire vertices. -/
@[simp] theorem incidenceCongr_wire (w : Wire) :
    (A.incidenceCongr B wire port localEquiv oldPort oldWire).vertex (.inl w) = .inl (wire w) := rfl

/-- The incidence congruence sends a local vertex of a coupon to the corresponding local vertex in
    the other assembly. -/
theorem incidenceCongr_local (c : C) (v : A.Local c) :
    (A.incidenceCongr B wire port localEquiv oldPort oldWire).vertex (A.vertex c v) =
      B.vertex c ((localEquiv c).vertex v) :=
  assemblyCongr_at A B wire port localEquiv oldPort oldWire c v

end SymPlGH.TwoSorted.NativeSeamGraph
