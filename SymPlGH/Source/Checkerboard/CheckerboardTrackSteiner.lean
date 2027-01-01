module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackSeparation
public import SymPlGH.Source.NamedSteinerForest

/-!
# Live vertex and face trees in the original track carrier

A used forest edge contributes both of its tracks on the relevant
side. The selected carrier also keeps each terminal point, including
a lone point when no track is needed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph

variable {code : MapCode} (well : code.WellFormed)

abbrev CheckerboardTrackSteiner.p := code.rotationPermutation well
open CheckerboardTrackSteiner
abbrev CheckerboardTrackSteiner.face := p well * code.pairingPermutation well
abbrev CheckerboardTrackSteiner.G := code.checkerboardTrackGraph well

/-- The subgraph on actual track occurrences, including specified
terminal points even if the edge set is empty. -/
def checkerboardTrackSubgraph (tracks : Set code.CheckerboardTrack)
    (terminal : Set (code.CheckerboardTrackPoint well)) : SelectedSubgraph (G well) where
  edges := tracks
  vertices := terminal ∪ {v | ∃ e ∈ tracks, (G well).src e = v ∨ (G well).dst e = v}
  source_mem e live := Or.inr ⟨e,live,Or.inl rfl⟩
  target_mem e live := Or.inr ⟨e,live,Or.inr rfl⟩

abbrev vertexEdges (primal : Set code.CanonicalEdgeDart) (terminal : Set (OrbitQuotient (p well))) :=
  namedSteinerEdges (code.checkerboardEdgeSource (p well)) (code.checkerboardEdgeTarget (p well)) primal terminal

abbrev faceEdges (dual : Set code.CanonicalEdgeDart) (terminal : Set (OrbitQuotient (face well))) :=
  namedSteinerEdges (code.checkerboardEdgeSource (face well)) (code.checkerboardEdgeTarget (face well)) dual terminal

/-- Both original half-edges of each selected primal edge, and
the original vertices that are terminals. -/
def checkerboardPrimalSteinerTree (primal : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (p well))) : SelectedSubgraph (G well) :=
  checkerboardTrackSubgraph well
    {arc | match arc with
      | .inl d => code.checkerboardEdgeName well d ∈ vertexEdges well primal terminal
      | .inr _ => False}
    (Sum.inl '' terminal)

/-- Both original face-side tracks of each selected dual edge,
and the original face centres that are terminals. -/
def checkerboardDualSteinerTree (dual : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (face well))) : SelectedSubgraph (G well) :=
  checkerboardTrackSubgraph well
    {arc | match arc with
      | .inl _ => False
      | .inr d => code.checkerboardEdgeName well d ∈ faceEdges well dual terminal}
    ((fun f => Sum.inr (Sum.inr f)) '' terminal)

/-- The edges of the primal Steiner tree built from the primal edges of `history` lie in the forest
    tracks of `history`. -/
theorem checkerboardPrimalSteinerTree_edges (history : List NumericCheckerboardEdit)
    (terminal : Set (OrbitQuotient (p well))) :
    (checkerboardPrimalSteinerTree well (code.checkerboardPrimalEdges history) terminal).edges ⊆
      code.checkerboardForestTracks well history := by
  rintro (d | d) live
  · exact live.1
  · exact False.elim live

private theorem reachable_symm {V E : Type*} {graph : MultiGraph V E}
    (subgraph : SelectedSubgraph graph) {u v : V} (path : subgraph.Reachable u v) :
    subgraph.Reachable v u := by
  induction path with
  | refl x member => exact .refl x member
  | forward e used => exact .backward e used
  | backward e used => exact .forward e used
  | trans _ _ left right => exact .trans right left

/-- Expand each named edge of a path by its supplied literal track path. -/
theorem reachable_of_namedPath {V E W F : Type*} {graph : MultiGraph W F}
    (subgraph : SelectedSubgraph graph) (s t : E → V) (edges : Set E) (place : V → W)
    (pathEdge : ∀ e ∈ edges, subgraph.Reachable (place (s e)) (place (t e)))
    {u v : V} (path : NamedEdgeConnected s t edges u v)
    (source_mem : place u ∈ subgraph.vertices) :
    subgraph.Reachable (place u) (place v) := by
  have fromPath : u = v ∨ subgraph.Reachable (place u) (place v) := by
    clear source_mem
    induction path with
    | rel x y step =>
      obtain ⟨e,live,rfl,rfl⟩ := step
      exact Or.inr (pathEdge e live)
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | connected
      · exact Or.inl rfl
      · exact Or.inr (reachable_symm subgraph connected)
    | trans x y z _ _ first second =>
      rcases first with rfl | first <;> rcases second with rfl | second
      · exact Or.inl rfl
      · exact Or.inr second
      · exact Or.inr first
      · exact Or.inr (.trans first second)
  rcases fromPath with rfl | connected
  · exact .refl _ source_mem
  · exact connected

private theorem vertexSteiner_path (primal : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (p well))) (e : code.CanonicalEdgeDart)
    (member : e ∈ vertexEdges well primal terminal) :
    (checkerboardPrimalSteinerTree well primal terminal).Reachable
      (.inl (code.checkerboardEdgeSource (p well) e)) (.inl (code.checkerboardEdgeTarget (p well) e)) := by
  let tree := checkerboardPrimalSteinerTree well primal terminal
  have same : code.checkerboardEdgeName well e.val = e := Subtype.ext (min_eq_left e.prop.le)
  have first : (Sum.inl e.val : code.CheckerboardTrack) ∈ tree.edges := by
    change code.checkerboardEdgeName well e.val ∈ vertexEdges well primal terminal
    rw [same]
    exact member
  have second : (Sum.inl (code.pairing e.val) : code.CheckerboardTrack) ∈ tree.edges := by
    change code.checkerboardEdgeName well (code.pairing e.val) ∈ vertexEdges well primal terminal
    rw [code.checkerboardEdgeName_mate well,same]
    exact member
  have opposite := code.checkerboardMidpoint_mate well e.val
  refine .trans (.forward _ first) ?_
  change tree.Reachable (code.checkerboardMidpoint well e.val) _
  rw [← opposite]
  exact .backward _ second

private theorem faceSteiner_path (dual : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (face well))) (e : code.CanonicalEdgeDart)
    (member : e ∈ faceEdges well dual terminal) :
    (checkerboardDualSteinerTree well dual terminal).Reachable
      (.inr (.inr (code.checkerboardEdgeSource (face well) e)))
      (.inr (.inr (code.checkerboardEdgeTarget (face well) e))) := by
  let tree := checkerboardDualSteinerTree well dual terminal
  have same : code.checkerboardEdgeName well e.val = e := Subtype.ext (min_eq_left e.prop.le)
  have first : (Sum.inr e.val : code.CheckerboardTrack) ∈ tree.edges := by
    change code.checkerboardEdgeName well e.val ∈ faceEdges well dual terminal
    rw [same]
    exact member
  have second : (Sum.inr (code.pairing e.val) : code.CheckerboardTrack) ∈ tree.edges := by
    change code.checkerboardEdgeName well (code.pairing e.val) ∈ faceEdges well dual terminal
    rw [code.checkerboardEdgeName_mate well,same]
    exact member
  have opposite := code.checkerboardMidpoint_mate well e.val
  refine .trans (.backward _ first) ?_
  change tree.Reachable (code.checkerboardMidpoint well e.val) _
  rw [← opposite]
  exact .forward _ second

local instance (code : MapCode) : Finite code.CanonicalEdgeDart :=
  Finite.of_injective (fun e : code.CanonicalEdgeDart => e.val) Subtype.val_injective

/-- Each point of the live primal subtree is connected to an original
terminal vertex by its own selected tracks. -/
theorem checkerboardPrimalSteinerTree_to_terminal (primal : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (p well)))
    (forest : NamedEdgeForest (code.checkerboardEdgeSource (p well))
      (code.checkerboardEdgeTarget (p well)) primal)
    (connected : ∀ a ∈ terminal, ∀ b ∈ terminal,
      NamedEdgeConnected (code.checkerboardEdgeSource (p well)) (code.checkerboardEdgeTarget (p well)) primal a b)
    (v : code.CheckerboardTrackPoint well)
    (member : v ∈ (checkerboardPrimalSteinerTree well primal terminal).vertices) :
    ∃ u ∈ terminal, (checkerboardPrimalSteinerTree well primal terminal).Reachable (.inl u) v := by
  let tree := checkerboardPrimalSteinerTree well primal terminal
  rcases member with ⟨u,inside,rfl⟩ | ⟨a,used,which⟩
  · exact ⟨u,inside,.refl _ (Or.inl ⟨u,inside,rfl⟩)⟩
  · rcases a with d | d
    · let e := code.checkerboardEdgeName well d
      obtain ⟨u,hu,sourcePath,targetPath⟩ := namedSteinerEdges_endpoints _ _ forest connected
        (show e ∈ vertexEdges well primal terminal from used)
      have edgeEnds := code.checkerboardEdgeName_ends (p well) well d
      have reaches : NamedEdgeConnected (code.checkerboardEdgeSource (p well)) (code.checkerboardEdgeTarget (p well))
          (vertexEdges well primal terminal) u ⟦d⟧ := by
        rcases edgeEnds with ⟨first,_⟩ | ⟨_,first⟩
        · rw [← first]
          exact sourcePath
        · rw [← first]
          exact targetPath
      have via : tree.Reachable (.inl u) ((G well).src (.inl d)) :=
        reachable_of_namedPath _ _ _ _ Sum.inl (vertexSteiner_path well primal terminal)
          reaches (Or.inl ⟨u,hu,rfl⟩)
      rcases which with path | path
      · exact ⟨u,hu,path ▸ via⟩
      · exact ⟨u,hu,path ▸ SelectedSubgraph.Reachable.trans via (.forward _ used)⟩
    · exact False.elim used

/-- Each point of the live dual subtree is connected to an original
terminal face centre by its own selected tracks. -/
theorem checkerboardDualSteinerTree_to_terminal (dual : Set code.CanonicalEdgeDart)
    (terminal : Set (OrbitQuotient (face well)))
    (forest : NamedEdgeForest (code.checkerboardEdgeSource (face well))
      (code.checkerboardEdgeTarget (face well)) dual)
    (connected : ∀ a ∈ terminal, ∀ b ∈ terminal,
      NamedEdgeConnected (code.checkerboardEdgeSource (face well)) (code.checkerboardEdgeTarget (face well)) dual a b)
    (v : code.CheckerboardTrackPoint well)
    (member : v ∈ (checkerboardDualSteinerTree well dual terminal).vertices) :
    ∃ u ∈ terminal, (checkerboardDualSteinerTree well dual terminal).Reachable (.inr (.inr u)) v := by
  let tree := checkerboardDualSteinerTree well dual terminal
  rcases member with ⟨u,inside,rfl⟩ | ⟨a,used,which⟩
  · exact ⟨u,inside,.refl _ (Or.inl ⟨u,inside,rfl⟩)⟩
  · rcases a with d | d
    · exact False.elim used
    · let e := code.checkerboardEdgeName well d
      obtain ⟨u,hu,sourcePath,targetPath⟩ := namedSteinerEdges_endpoints _ _ forest connected
        (show e ∈ faceEdges well dual terminal from used)
      have edgeEnds := code.checkerboardEdgeName_ends (face well) well d
      have reaches : NamedEdgeConnected (code.checkerboardEdgeSource (face well)) (code.checkerboardEdgeTarget (face well))
          (faceEdges well dual terminal) u ⟦d⟧ := by
        rcases edgeEnds with ⟨first,_⟩ | ⟨_,first⟩
        · rw [← first]
          exact sourcePath
        · rw [← first]
          exact targetPath
      have via : tree.Reachable (.inr (.inr u)) ((G well).dst (.inr d)) :=
        reachable_of_namedPath _ _ _ _ (fun f => Sum.inr (Sum.inr f)) (faceSteiner_path well dual terminal)
          reaches (Or.inl ⟨u,hu,rfl⟩)
      rcases which with path | path
      · exact ⟨u,hu,path ▸ SelectedSubgraph.Reachable.trans via (.backward _ used)⟩
      · exact ⟨u,hu,path ▸ via⟩

end SymPlGH.Source.MapCode
