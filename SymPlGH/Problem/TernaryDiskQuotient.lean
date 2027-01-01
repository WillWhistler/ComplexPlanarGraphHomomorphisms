module

public import SymPlGH.Problem.TernaryDiskPatches

/-!
# Preserve variable identities through ternary disk insertion

The contracted trees use exactly the original variables.
The new private vertices and any retained ternary centres
remain distinct after the contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TernaryDiskSubstitution

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E R S : Type} {W F : S → Type}

/-- The vertex map of the disk at `u`: its ports go to the ternary ports and its private vertices
    to their own copies. -/
def attachedVertex (ports : (R ⊕ S) → Fin 3 → V) (u : S) :
    Fin 3 ⊕ W u → V ⊕ (Σ u,W u)
  | .inl i => .inl (ports (.inr u) i)
  | .inr w => .inr ⟨u,w⟩

/-- The graph with a disk attached at the ports of each selected ternary vertex. -/
def diskGraph (src dst : E → V) (ports : (R ⊕ S) → Fin 3 → V)
    (inner : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u)) :
    MultiGraph (V ⊕ (Σ u,W u)) (E ⊕ (Σ u,F u)) where
  src := Sum.elim (Sum.inl ∘ src) fun e => attachedVertex ports e.1 ((inner e.1).src e.2)
  dst := Sum.elim (Sum.inl ∘ dst) fun e => attachedVertex ports e.1 ((inner e.1).dst e.2)

/-- The incidence graph of the disk graph with the remaining ternary vertices. -/
def diskIncidence (src dst : E → V) (ports : (R ⊕ S) → Fin 3 → V)
    (inner : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u)) :
    MultiGraph ((V ⊕ (Σ u,W u)) ⊕ R) (IncidenceEdge (E ⊕ (Σ u,F u)) R) :=
  let G := diskGraph src dst ports inner
  incidenceGraph G.src G.dst (fun r i => .inl (ports (.inl r) i))

variable {src dst : E → V} {ports : (R ⊕ S) → Fin 3 → V}
variable {D : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
    (cut : D.Trimming radius) (inner : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u))

private def owner : PatchVertex V E R W → (V ⊕ (Σ u,W u)) ⊕ R
  | .inl p => .inl (.inl (ExpansionTree.owner (src := src) (dst := dst) (ports := ports) (.inl p)))
  | .inr ⟨.inl v,_⟩ => .inl (.inl v)
  | .inr ⟨.inr (.inl r),_⟩ => .inr r
  | .inr ⟨.inr (.inr u),w⟩ => .inl (.inr ⟨u,w⟩)

private def kept : IncidenceEdge (E ⊕ (Σ u,F u)) R → PatchEdge cut F
  | .inl (.inl e) => .inl (.inl e)
  | .inl (.inr ⟨u,e⟩) => .inr ⟨.inr (.inr u),e⟩
  | .inr (r,i) => .inr ⟨.inr (.inl r),i⟩

private theorem owner_embeddedDisk (u : S) (z : Fin 3 ⊕ W u) :
    owner (src := src) (dst := dst) (ports := ports)
      (cut.embedPatchVertex (DiskPrivate W) (.inr (.inr u)) (insideNumber cut u z)) =
      .inl (attachedVertex ports u z) := by
  rcases z with i | w <;> rfl

private theorem quotient_eq :
    (assembled cut inner).quotientGraph
      (owner (src := src) (dst := dst) (ports := ports)) (kept cut) = diskIncidence src dst ports inner := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    rcases e with (e | ⟨u,j⟩) | ⟨r,i⟩
    · rfl
    · exact owner_embeddedDisk cut u ((inner u).src j)
    · rfl
  · funext e
    rcases e with (e | ⟨u,j⟩) | ⟨r,i⟩
    · rfl
    · exact owner_embeddedDisk cut u ((inner u).dst j)
    · rfl

variable [Fintype V] [Fintype E] [Fintype R] [Fintype S] [∀ u,Fintype (F u)] [∀ u,Fintype (W u)]

end SymPlGH.MixedTriangles.TernaryDiskSubstitution
