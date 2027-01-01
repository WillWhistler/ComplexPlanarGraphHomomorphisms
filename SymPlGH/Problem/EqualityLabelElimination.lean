module

public import SymPlGH.Problem.Marked.MarkedEdgeContraction

/-!
# Eliminating equality-labelled edges from a marked planar graph

Contract an equality occurrence between distinct vertices and erase
an equality loop. Every pin follows the vertex identification, and
the marked occurrence keeps its place between the chosen pins.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E I C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
  [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- Equality edges can be eliminated with exact values at every
pin assignment. The marked edge certifies the designated cofacial
pair even if the contraction identifies the two pins. -/
theorem exists_equality_free_markedGraph
    (tables : Set (Matrix C C K))
    (G : MultiGraph V E) (W : E → Matrix C C K)
    (ports : I → V) (u v : I)
    (planarity : (G.withEdge (ports u) (ports v)).Planar)
    (labels : ∀ e, W e ∈ tables ∨ W e = 1) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V')
      (H : MultiGraph V' E') (Z : E' → Matrix C C K) (next : I → V'),
      (H.withEdge (next u) (next v)).Planar ∧ (∀ e, Z e ∈ tables) ∧
        ∀ pins, pinnedPlaneGraphValue G W ports pins = pinnedPlaneGraphValue H Z next pins := by
  generalize size_eq : Fintype.card E = size
  induction size using Nat.strong_induction_on generalizing V E with
  | ind size lower =>
    by_cases all : ∀ e, W e ∈ tables
    · exact ⟨V,E,inferInstance,inferInstance,inferInstance,G,W,ports,planarity,all,fun _ => rfl⟩
    obtain ⟨e,notAllowed⟩ := not_forall.mp all
    have identity : W e = 1 := (labels e).resolve_left notAllowed
    let Rem := {f : E // f ≠ e}
    have fewer : Fintype.card Rem < size :=
      size_eq ▸ Fintype.card_subtype_lt (p := fun f => f ≠ e) (not_not.mpr rfl)
    rcases eq_or_ne (G.src e) (G.dst e) with loop | separate
    · let A := eraseOccurrence G e
      have plane := withEdge_planar_erase G (ports u) (ports v) e planarity
      obtain ⟨V',E',_,_,_,H,Z,new,hH,hZ,value⟩ :=
        lower (Fintype.card Rem) fewer A (fun f => W f.val) ports plane
          (fun f => labels f.val) rfl
      exact ⟨V',E',inferInstance,inferInstance,inferInstance,H,Z,new,hH,hZ,fun pins =>
        (pinnedPlaneGraphValue_erase_equalityLoop G W e loop identity ports pins).trans (value pins)⟩
    · let A := G.contractEdge e separate
      let newPorts := G.contractVertex e separate ∘ ports
      have plane := withEdge_planar_contract G (ports u) (ports v) e separate planarity
      obtain ⟨V',E',_,_,_,H,Z,new,hH,hZ,value⟩ :=
        lower (Fintype.card Rem) fewer A (fun f => W f.val) newPorts plane
          (fun f => labels f.val) rfl
      exact ⟨V',E',inferInstance,inferInstance,inferInstance,H,Z,new,hH,hZ,fun pins =>
        (pinnedPlaneGraphValue_contract_equality G W e separate identity ports pins).trans (value pins)⟩

end SymPlGH
