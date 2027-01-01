module

public import SymPlGH.Problem.Ordered.OrderedThreePortBall
public import SymPlGH.Problem.TernaryVariableForest
public import PlanarHom.PlaneDrawingReverse

/-!
# Substitute ordered disks at selected ternary vertices

The old ternaries keep their stars. For each replaced
occurrence the measured three ports carry the selected disk.
The variable forest is unchanged in this larger drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TernaryDiskSubstitution

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing unitInterval
open scoped Classical

variable {V E R S : Type} {W F : S → Type} {src dst : E → V}
variable {ports : (R ⊕ S) → Fin 3 → V}
variable {D : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : D.Trimming radius)
variable (inner : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u))

/-- The private vertices of a patch: a single vertex, the centre of the radial star or triangle, at
    a variable or unselected ternary vertex, and those of the disk at a selected one. -/
def DiskPrivate (W : S → Type) : V ⊕ (R ⊕ S) → Type
  | .inl _ => Unit
  | .inr (.inl _) => Unit
  | .inr (.inr u) => W u

/-- The edges of a patch: a radial star at a variable, a triangle at an unselected ternary vertex,
    and the disk edges at a selected one. -/
def DiskEdge (F : S → Type) : V ⊕ (R ⊕ S) → Type
  | .inl v => cut.PortAt (.inl v)
  | .inr (.inl _) => Fin 3
  | .inr (.inr u) => F u

def starNumber (u : R) : cut.PortAt (.inr (.inl u)) ≃ Fin 3 :=
  (trianglePortOrder cut (.inl u)).symm

/-- The identification of the three disk ports with the cut ports of the ternary vertex. -/
def insideNumber (u : S) : Fin 3 ⊕ W u ≃ cut.PortAt (.inr (.inr u)) ⊕ W u :=
  (trianglePortOrder cut (.inr u)).sumCongr (Equiv.refl _)

/-- The patch at a vertex: a radial star, a triangle, or the substituted disk. -/
def patch (v : V ⊕ (R ⊕ S)) : MultiGraph (cut.PortAt v ⊕ DiskPrivate W v) (DiskEdge cut F v) :=
  match v with
  | .inl v => cut.radialStarGraph (.inl v)
  | .inr (.inl r) => (cut.radialStarGraph (.inr (.inl r))).reverse.reindex
      (Equiv.refl _) (starNumber cut r)
  | .inr (.inr s) => (inner s).reindex (insideNumber cut s) (Equiv.refl _)

/-- The vertices of the assembled graph: the ends of the incidences and the private patch vertices. -/
abbrev PatchVertex (V E R : Type) (W : S → Type) :=
  (IncidenceEdge E (R ⊕ S) × Bool) ⊕ Σ v : V ⊕ (R ⊕ S), DiskPrivate W v

/-- The edges of the assembled graph: the incidences and the patch edges. -/
abbrev PatchEdge (F : S → Type) :=
  IncidenceEdge E (R ⊕ S) ⊕ Σ v : V ⊕ (R ⊕ S), DiskEdge cut F v

/-- The graph assembled from the patches. -/
def assembled : MultiGraph (PatchVertex V E R W) (PatchEdge cut F) :=
  cut.assembledGraph (DiskPrivate W) (DiskEdge cut F) (patch cut inner)

/-- The embedding of the vertices of the variable forest into the assembled graph. -/
def forestVertex : PatchedVertex E (R ⊕ S) V ↪ PatchVertex V E R W where
  toFun
    | .inl p => .inl p
    | .inr ⟨.inl v,z⟩ => .inr ⟨.inl v,z⟩
    | .inr ⟨.inr _,z⟩ => z.elim
  inj' := by
    rintro (p | ⟨v | _,u⟩) (q | ⟨w | _,z⟩) h
    · cases h
      rfl
    · cases h
    · exact z.elim
    · cases h
    · cases h
      rfl
    · exact z.elim
    all_goals exact u.elim

/-- The embedding of the edges of the variable forest into the assembled graph. -/
def forestEdge : VariableForest.Edge cut ↪ PatchEdge cut F where
  toFun
    | .inl e => .inl e
    | .inr ⟨v,p⟩ => .inr ⟨.inl v,p⟩
  inj' := by
    rintro (e | ⟨v,p⟩) (f | ⟨w,q⟩) h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
      rfl

/-- The variable forest is a subgraph of the assembled graph. -/
def forest : IncidenceEmbedding (VariableForest.graph cut) (assembled cut inner) where
  vertex := forestVertex
  edge := forestEdge cut
  src_eq := by rintro (e | ⟨v,p⟩) <;> rfl
  dst_eq := by rintro (e | ⟨v,p⟩) <;> rfl

end SymPlGH.MixedTriangles.TernaryDiskSubstitution
