module

public import SymPlGH.Problem.TernaryDiskCofacial

/-!
# Substitute ordered mixed disks without erasing their centers

The inner incidence graphs attach along three ordered variable
ports. Original ternary centers and those in the inserted disks
remain separate occurrence sets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH.MixedTriangles.TernaryDiskSubstitution
open scoped Classical

/-- View the ternary centers as interior vertices of the drawing.
Their labels still belong to their separate occurrence set. -/
def orderedMixedIncidence {n : ℕ} {W F Q : Type} (G : MultiGraph (Fin n ⊕ W) F)
    (port : Q → Fin 3 → (Fin n ⊕ W)) : MultiGraph (Fin n ⊕ (W ⊕ Q)) (IncidenceEdge F Q) :=
  (incidenceGraph G.src G.dst port).reindex (Equiv.sumAssoc (Fin n) W Q) (Equiv.refl _)

namespace TwoTerminalNetwork

variable {I E R S : Type} {W F Q : S → Type}

/-- Retain each inserted ternary center, without evaluating or
replacing its three ordered incidences. -/
def substituteMixedDisks (N : TwoTerminalNetwork I E (R ⊕ S))
    (G : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u))
    (port : ∀ u, Q u → Fin 3 → (Fin 3 ⊕ W u)) :
    TwoTerminalNetwork (I ⊕ (Σ u,W u)) (E ⊕ (Σ u,F u)) (R ⊕ (Σ u,Q u)) :=
  let T := N.substituteTernaryDisks G
  ⟨T.binary,Sum.elim T.ports (fun r i =>
    Equiv.sumAssoc Bool I (Σ u,W u) (attachedVertex N.ports r.1 (port r.1 r.2 i)))⟩

private def collectCenters :
    ((I ⊕ (Σ u,W u ⊕ Q u)) ⊕ R) ≃ ((I ⊕ (Σ u,W u)) ⊕ (R ⊕ (Σ u,Q u))) where
  toFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr ⟨u,.inl w⟩) => .inl (.inr ⟨u,w⟩)
    | .inl (.inr ⟨u,.inr q⟩) => .inr (.inr ⟨u,q⟩)
    | .inr r => .inr (.inl r)
  invFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr ⟨u,w⟩) => .inl (.inr ⟨u,.inl w⟩)
    | .inr (.inl r) => .inr r
    | .inr (.inr ⟨u,q⟩) => .inl (.inr ⟨u,.inr q⟩)
  left_inv := by rintro ((v | ⟨u,w | q⟩) | r) <;> rfl
  right_inv := by rintro ((v | ⟨u,w⟩) | (r | ⟨u,q⟩)) <;> rfl

private def collectSpokes :
    IncidenceEdge (E ⊕ (Σ u,IncidenceEdge (F u) (Q u))) R ≃
      IncidenceEdge (E ⊕ (Σ u,F u)) (R ⊕ (Σ u,Q u)) where
  toFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr ⟨u,.inl f⟩) => .inl (.inr ⟨u,f⟩)
    | .inl (.inr ⟨u,.inr (q,i)⟩) => .inr (.inr ⟨u,q⟩,i)
    | .inr (r,i) => .inr (.inl r,i)
  invFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr ⟨u,f⟩) => .inl (.inr ⟨u,.inl f⟩)
    | .inr (.inl r,i) => .inr (r,i)
    | .inr (.inr ⟨u,q⟩,i) => .inl (.inr ⟨u,.inr (q,i)⟩)
  left_inv := by rintro ((e | ⟨u,f | ⟨q,i⟩⟩) | ⟨r,i⟩) <;> rfl
  right_inv := by rintro ((e | ⟨u,f⟩) | ⟨r | ⟨u,q⟩,i⟩) <;> rfl

private def substitutionIncidence (N : TwoTerminalNetwork I E (R ⊕ S))
    (G : ∀ u, MultiGraph (Fin 3 ⊕ W u) (F u))
    (port : ∀ u, Q u → Fin 3 → (Fin 3 ⊕ W u)) :
    IncidenceEquiv
      (N.substituteTernaryDisks (fun u => orderedMixedIncidence (G u) (port u))).incidenceGadget
      (N.substituteMixedDisks G port).incidenceGadget where
  vertex := (Equiv.refl Bool).sumCongr collectCenters
  edge := collectSpokes
  src_eq := by
    rintro ((e | ⟨u,f | ⟨q,i⟩⟩) | ⟨r,i⟩)
    · rcases source : N.binary.src e with pin | privateVertex <;>
        simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,diskGraph,source]
    · rcases source : (G u).src f with j | w
      · rcases atPort : N.ports (.inr u) j with pin | privateVertex <;>
          simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
            orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
            diskGraph,attachedVertex,source,atPort]
      · simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
          diskGraph,attachedVertex,source]
    · rcases source : port u q i with j | w
      · rcases atPort : N.ports (.inr u) j with pin | privateVertex <;>
          simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
            orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
            diskGraph,attachedVertex,source,atPort]
      · simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
          diskGraph,attachedVertex,source]
    · rcases source : N.ports (.inl r) i with pin | privateVertex <;>
        simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,source]
  dst_eq := by
    rintro ((e | ⟨u,f | ⟨q,i⟩⟩) | ⟨r,i⟩)
    · rcases target : N.binary.dst e with pin | privateVertex <;>
        simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,diskGraph,target]
    · rcases target : (G u).dst f with j | w
      · rcases atPort : N.ports (.inr u) j with pin | privateVertex <;>
          simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
            orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
            diskGraph,attachedVertex,target,atPort]
      · simp [collectCenters,collectSpokes,substituteMixedDisks,substituteTernaryDisks,
          orderedMixedIncidence,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
          diskGraph,attachedVertex,target]
    · rfl
    · rfl

end TwoTerminalNetwork
end SymPlGH.MixedTriangles
