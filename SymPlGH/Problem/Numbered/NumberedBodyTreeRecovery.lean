module

public import SymPlGH.Problem.Numbered.NumberedBodyTreeScan
public import SymPlGH.Problem.Placed.PlacedBodyTreeRead
public import SymPlGH.Problem.RedexAttachmentPortRoster

/-!
# Recover the actual old tree from its selected parent darts

A selected record attaches its literal old occurrence at a fresh head.
The retained list contains one name per selected edge, and its site set
is exactly the original connected component of the chosen root.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SelectedSubgraph

open Set Relation Kasteleyn SymPlGH SymPlGH.Source SymPlGH.Bridge

variable {V E : Type} {G : MultiGraph V E} (body : SelectedSubgraph G)
  (site : V ↪ ℕ) (edges : List E) (root : V)

local notation "Address" => Fin edges.length × Bool
local notation "rows" => numberedBodyTreeDarts (body.numberedBodyTreeIncidence site edges)
local notation "endpoints" => List.map Prod.snd rows

/-- A selected parent address decodes to the original direction of
its literal edge occurrence. -/
def numberedBodyTreeRecord (a : Address) : BodyTreeRecord :=
  (site (G.dartPair (edges.get a.1,a.2)).2,(a.1.val,a.2))

private theorem sites_of_namedPath (T : SelectedSubgraph G) {a b : V}
    (path : NamedEdgeConnected G.src G.dst T.edges a b) : a ∈ T.vertices ↔ b ∈ T.vertices := by
  induction path with
  | rel _ _ step =>
    obtain ⟨e,live,rfl,rfl⟩ := step
    exact iff_of_true (T.source_mem e live) (T.target_mem e live)
  | refl => rfl
  | symm _ _ _ prior => exact prior.symm
  | trans _ _ _ _ _ first last => exact first.trans last

private theorem recover_numberedBodyTree_prefix (rootLive : root ∈ body.vertices)
    {reached : List ℕ} {selected : List (ℕ × ℕ)}
    (history : NumericPrimalTreeChain (endpoints) (site root) reached selected) :
    ∃ (T : SelectedSubgraph G) (darts : List Address),
      (∀ v, v ∈ T.vertices ↔ site v ∈ reached) ∧
      T.vertices ⊆ body.vertices ∧ T.edges ⊆ body.edges ∧
      (∀ v ∈ T.vertices, NamedEdgeConnected G.src G.dst T.edges root v) ∧
      NamedEdgeForest G.src G.dst T.edges ∧
      (darts.map (fun d => edges.get d.1)).Nodup ∧
      (∀ e, e ∈ T.edges ↔ e ∈ darts.map (fun d => edges.get d.1)) ∧
      selected.map (fun r => (r.1,((rows)[r.2]?.getD ((0,false),(0,0))).1)) =
        darts.map (numberedBodyTreeRecord (G := G) site edges) := by
  induction history with
  | root =>
    refine ⟨SelectedSubgraph.singletonOwner root,[],?_,?_,empty_subset _,?_,?_,by simp,by simp [SelectedSubgraph.singletonOwner],rfl⟩
    · intro v
      simp [SelectedSubgraph.singletonOwner,site.injective.eq_iff]
    · exact singleton_subset_iff.mpr rootLive
    · intro v atRoot
      exact (mem_singleton_iff.mp atRoot).symm ▸ EqvGen.refl root
    · intro e off
      exact (notMem_empty e off).elim
  | @extend reached selected child dart parent earlier hdart hedge parentHere childAbsent ih =>
    obtain ⟨T,named,siteRead,inside,kept,connected,forest,distinct,edgeRead,recordRead⟩ := ih
    have rank : dart < (rows).length := by simpa only [List.length_map] using hdart
    let row := (rows)[dart]
    have entry : row.2 = (parent,child) := by
      simpa only [List.getElem?_eq_getElem hdart,Option.getD_some,List.getElem_map,row] using hedge
    obtain ⟨i,direction,live,name⟩ := body.numberedBodyTreeDarts_decode site edges row (List.getElem_mem rank)
    let a : Dart E := (edges.get i,direction)
    let parentSite := (G.dartPair a).1
    let childSite := (G.dartPair a).2
    have pair : (site parentSite,site childSite) = (parent,child) := (congrArg Prod.snd name).symm.trans entry
    have before : site parentSite = parent := congrArg Prod.fst pair
    have after : site childSite = child := congrArg Prod.snd pair
    have parentLive : parentSite ∈ T.vertices := (siteRead _).mpr (before.symm ▸ parentHere)
    have childFresh : childSite ∉ T.vertices := fun there => childAbsent (after ▸ (siteRead _).mp there)
    let next := T.attachOccurrence a.1
    have vertices : next.vertices = Insert.insert childSite T.vertices := by
      ext v
      change v ∈ (T.attachOccurrence a.1).vertices ↔ v ∈ Insert.insert childSite T.vertices
      rw [T.attachOccurrence_vertices_at_head a parentLive,mem_union,mem_singleton_iff,mem_insert_iff]
      exact or_comm
    have childLive : childSite ∈ body.vertices := by
      cases direction
      · exact body.source_mem _ live
      · exact body.target_mem _ live
    have newEdges : next.edges = Insert.insert a.1 T.edges := rfl
    have no_old : ¬ NamedEdgeConnected G.src G.dst T.edges parentSite childSite :=
      fun path => childFresh ((sites_of_namedPath T path).mp parentLive)
    have apart : ¬ NamedEdgeConnected G.src G.dst T.edges (G.src a.1) (G.dst a.1) := by
      cases direction
      · exact fun path => no_old (EqvGen.symm _ _ path)
      · exact no_old
    have unused : a.1 ∉ T.edges := fun old => apart (EqvGen.rel _ _ ⟨a.1,old,rfl,rfl⟩)
    have forward : NamedEdgeConnected G.src G.dst next.edges parentSite childSite := by
      have actual : NamedEdgeConnected G.src G.dst next.edges (G.src a.1) (G.dst a.1) :=
        EqvGen.rel _ _ ⟨a.1,mem_insert _ _,rfl,rfl⟩
      cases direction
      · exact EqvGen.symm _ _ actual
      · exact actual
    have earlierPath (v : V) (there : v ∈ T.vertices) : NamedEdgeConnected G.src G.dst next.edges root v :=
      namedEdgeConnected_mono _ _ (subset_insert _ _) _ _ (connected v there)
    refine ⟨next,named ++ [(i,direction)],?_,vertices ▸ insert_subset childLive inside,insert_subset live kept,
      ?_,namedEdgeForest_insert _ _ forest apart,?_,?_,?_⟩
    · intro v
      rw [vertices,mem_insert_iff,siteRead,List.mem_append,List.mem_singleton,← after,site.injective.eq_iff]
      exact or_comm
    · intro v there
      rcases mem_insert_iff.mp (vertices ▸ there) with incoming | stays
      · exact incoming.symm ▸ EqvGen.trans _ _ _ (earlierPath parentSite parentLive) forward
      · exact earlierPath v stays
    · rw [List.map_append,List.map_singleton]
      apply distinct.append (List.nodup_singleton _)
      intro e earlier seen
      have eq : e = edges.get i := List.mem_singleton.mp seen
      have old : edges.get i ∈ named.map (fun d => edges.get d.1) := eq ▸ earlier
      exact unused ((edgeRead _).mpr old)
    · intro e
      rw [newEdges,mem_insert_iff,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,edgeRead]
      exact or_comm
    · rw [List.map_append,List.map_append,recordRead,List.map_singleton,List.map_singleton,List.getElem?_eq_getElem rank,
        Option.getD_some]
      exact congrArg (fun x => _ ++ [x]) (Prod.ext after.symm (congrArg Prod.fst name))

/-- The paid scan prints a spanning tree of the actual root component.
Its directions, undirected positions, and original endpoint reads are
literal, including when the incidence has parallel edges and loops. -/
theorem exists_numberedBodyRootedTree (rootLive : root ∈ body.vertices)
    (complete : ∀ e ∈ body.edges, e ∈ edges) :
    ∃ (T : SelectedSubgraph G) (darts : List Address),
      (∀ v, v ∈ T.vertices ↔ body.Reachable root v) ∧
      T.edges ⊆ body.edges ∧ root ∈ T.vertices ∧
      NamedEdgeForest G.src G.dst T.edges ∧ (∀ v ∈ T.vertices, T.Reachable root v) ∧
      (darts.map (fun d => edges.get d.1)).Nodup ∧
      (∀ e, e ∈ T.edges ↔ e ∈ darts.map (fun d => edges.get d.1)) ∧
      numberedBodyTreeProgram.run (body.numberedBodyTreeIncidence site edges,site root) =
        darts.map (numberedBodyTreeRecord (G := G) site edges) := by
  let scan := numericPrimalTreeStateProgram.run ((endpoints),site root)
  have history : NumericPrimalTreeChain (endpoints) (site root) scan.2.1 scan.2.2 := by
    dsimp only [scan]
    rw [numericPrimalTreeStateProgram_run]
    exact (numeric_primal_tree_prefix_chain _ _ _).2
  obtain ⟨T,darts,reads,_,kept,connected,forest,distinct,edgeRead,records⟩ :=
    body.recover_numberedBodyTree_prefix site edges root rootLive history
  have atRoot : root ∈ T.vertices := (reads _).mpr (history.reached_eq.symm ▸ List.mem_cons_self ..)
  refine ⟨T,darts,?_,kept,atRoot,forest,?_,distinct,edgeRead,?_⟩
  · intro v
    exact ⟨fun present => (body.reachable_iff_namedEdgeConnected rootLive).mpr
      (namedEdgeConnected_mono _ _ kept _ _ (connected v present)),
      fun reaches => (reads _).mpr (body.numberedBodyTree_reaches site edges complete reaches)⟩
  · exact fun v present => (T.reachable_iff_namedEdgeConnected atRoot).mpr (connected v present)
  · rw [numberedBodyTreeProgram_run,numericPrimalTreeSelectedProgram_run]
    simpa only [scan,numericPrimalTreeStateProgram_run] using records

end PlanarHom.MultiGraph.SelectedSubgraph
