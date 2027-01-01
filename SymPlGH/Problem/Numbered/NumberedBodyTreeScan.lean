module

public import SymPlGH.Problem.Numbered.NumberedBodyTreeProgram
public import SymPlGH.Problem.Body.BodySpanningForest
public import SymPlGH.Bridge.Numeric.NumericPrimalTreeFiniteCompletion

/-!
# Match the primal scan to the actual selected old occurrences

The printed positions distinguish parallel edges and both ends of a
loop. Every crossing of a reached set is read using a directed old
occurrence. The scan reaches a selected component using just its
physical incidence row as fuel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- A target with a crossing at every missing prefix is discovered
using only the one physically supplied marker per directed row. -/
theorem numericPrimalTreeStateProgram_reaches_of_cut (endpoints : List (ℕ × ℕ)) (root target : ℕ)
    (crosses : ∀ reached : List ℕ, root ∈ reached → target ∉ reached →
      ∃ edge ∈ endpoints, edge.1 ∈ reached ∧ edge.2 ∉ reached) :
    target ∈ (numericPrimalTreeStateProgram.run (endpoints,root)).2.1 := by
  let possible := root :: endpoints.map Prod.snd
  have start : root ∈ possible := List.mem_cons_self ..
  have endpoint (edge) (present : edge ∈ endpoints) : edge.2 ∈ possible :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem present)
  have targetLive : target ∈ possible := by
    by_contra missing
    obtain ⟨edge,printed,_,absent⟩ := crosses possible start missing
    exact absent (endpoint edge printed)
  rw [numericPrimalTreeStateProgram_run]
  let markers := List.replicate endpoints.length ()
  let reached := (stateAfter numericPrimalTreeStep (endpoints,([root],[])) markers).2.1
  change target ∈ reached
  by_contra missing
  have cut : NumericPrimalCutProperty endpoints [target] root := by
    intro row rooted outside
    obtain ⟨value,member,absent⟩ := outside
    obtain rfl := List.mem_singleton.mp member
    exact crosses row rooted absent
  have many : reached.length = markers.length + 1 :=
    numericPrimalTree_length_of_missing endpoints [target] root target cut (List.mem_singleton_self _) markers missing
  have history := (numeric_primal_tree_prefix_chain endpoints root markers).2
  have extra : (target :: reached).Nodup := List.nodup_cons.mpr ⟨missing,history.reached_nodup⟩
  have inside : target :: reached ⊆ possible := by
    intro a present
    exact (List.mem_cons.mp present).elim (fun h => h.symm ▸ targetLive)
      (history.reached_subset possible start endpoint a)
  have bound := extra.length_le_of_subset inside
  simp only [possible,List.length_cons,List.length_map,markers,List.length_replicate] at many bound
  omega

end SymPlGH.Bridge

namespace PlanarHom.MultiGraph.SelectedSubgraph

open Kasteleyn SymPlGH Set SymPlGH.Bridge

variable {V E : Type} {G : MultiGraph V E} (body : SelectedSubgraph G)
  (site : V ↪ ℕ) (edges : List E)

/-- The original positions, including unused or parallel edges,
remain in the marked induction input. -/
def numberedBodyTreeIncidence : List BodyEdgeMark := by
  classical
  exact edges.map (fun e => (decide (e ∈ body.edges),(site (G.src e),site (G.dst e))))

/-- Every original selected occurrence has both directed records. -/
theorem mem_numberedBodyTreeDarts_at (i : Fin edges.length) (direction : Bool) (live : edges.get i ∈ body.edges) :
    let a : Dart E := (edges.get i,direction)
    ((i.val,direction),(site (G.dartPair a).1,site (G.dartPair a).2)) ∈
      numberedBodyTreeDarts (body.numberedBodyTreeIncidence site edges) := by
  classical
  let marked := body.numberedBodyTreeIncidence site edges
  let row : BodyEdgeMark := (true,(site (G.src (edges.get i)),site (G.dst (edges.get i))))
  have index : i.val < marked.length := by simp [marked,numberedBodyTreeIncidence]
  have read : marked[i.val] = row := by
    simp only [marked,numberedBodyTreeIncidence,List.getElem_map,row]
    change (decide (edges.get i ∈ body.edges),_) = _
    rw [decide_eq_true live]
    simp only [List.get_eq_getElem]
  have named : (i.val,row) ∈ (marked.mapIdx fun j e => (j,e)).filter (fun x => x.2.1) :=
    List.mem_filter.mpr ⟨List.mem_mapIdx.mpr ⟨i.val,index,congrArg (fun e => (i.val,e)) read⟩,rfl⟩
  cases direction
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨(i.val,row),named,rfl⟩
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨(i.val,row),named,rfl⟩

/-- Restore the literal selected edge and its direction from a
position of the directed incidence scan. -/
theorem numberedBodyTreeDarts_decode (entry : BodyTreeDart)
    (present : entry ∈ numberedBodyTreeDarts (body.numberedBodyTreeIncidence site edges)) :
    ∃ (i : Fin edges.length) (direction : Bool), edges.get i ∈ body.edges ∧
      let a : Dart E := (edges.get i,direction)
      entry = ((i.val,direction),(site (G.dartPair a).1,site (G.dartPair a).2)) := by
  classical
  let marked := body.numberedBodyTreeIncidence site edges
  have atRow (p : ℕ × BodyEdgeMark)
      (kept : p ∈ (marked.mapIdx fun j e => (j,e)).filter (fun x => x.2.1)) :
      ∃ i : Fin edges.length, edges.get i ∈ body.edges ∧
        p = (i.val,(true,(site (G.src (edges.get i)),site (G.dst (edges.get i))))) := by
    obtain ⟨atIndex,taken⟩ := List.mem_filter.mp kept
    obtain ⟨j,bound,read⟩ := List.mem_mapIdx.mp atIndex
    let i : Fin edges.length := ⟨j,by simpa [marked,numberedBodyTreeIncidence] using bound⟩
    have old : marked[j] = (decide (edges.get i ∈ body.edges),
        (site (G.src (edges.get i)),site (G.dst (edges.get i)))) := by
      simp only [marked,numberedBodyTreeIncidence,List.getElem_map,List.get_eq_getElem,i]
    have live : edges.get i ∈ body.edges := by
      rw [← read,old] at taken
      exact of_decide_eq_true taken
    refine ⟨i,live,read.symm.trans ?_⟩
    rw [old,decide_eq_true live]
  rcases List.mem_append.mp present with forward | backward
  · obtain ⟨p,kept,read⟩ := List.mem_map.mp forward
    obtain ⟨i,live,rfl⟩ := atRow p kept
    exact ⟨i,true,live,read.symm⟩
  · obtain ⟨p,kept,read⟩ := List.mem_map.mp backward
    obtain ⟨i,live,rfl⟩ := atRow p kept
    exact ⟨i,false,live,read.symm⟩

/-- The old row supplies an exact directed crossing whenever a
reachable target is outside the current reached set. -/
theorem numberedBodyTreeDarts_crosses
    (complete : ∀ e ∈ body.edges, e ∈ edges) {root target : V} (path : body.Reachable root target)
    (reached : List ℕ) (rooted : site root ∈ reached) (missing : site target ∉ reached) :
    ∃ edge ∈ (numberedBodyTreeDarts (body.numberedBodyTreeIncidence site edges)).map Prod.snd,
      edge.1 ∈ reached ∧ edge.2 ∉ reached := by
  induction path with
  | refl _ _ => exact (missing rooted).elim
  | forward e live =>
    obtain ⟨i,name⟩ := List.mem_iff_get.mp (complete e live)
    have printed := body.mem_numberedBodyTreeDarts_at site edges i true (name.symm ▸ live)
    dsimp only at printed
    rw [name] at printed
    exact ⟨(site (G.src e),site (G.dst e)),List.mem_map_of_mem printed,rooted,missing⟩
  | backward e live =>
    obtain ⟨i,name⟩ := List.mem_iff_get.mp (complete e live)
    have printed := body.mem_numberedBodyTreeDarts_at site edges i false (name.symm ▸ live)
    dsimp only at printed
    rw [name] at printed
    exact ⟨(site (G.dst e),site (G.src e)),List.mem_map_of_mem printed,rooted,missing⟩
  | @trans a b c before after ihBefore ihAfter =>
    by_cases here : site b ∈ reached
    · exact ihAfter here missing
    · exact ihBefore rooted here

/-- All reachable original site IDs occur in the bounded primal scan. -/
theorem numberedBodyTree_reaches
    (complete : ∀ e ∈ body.edges, e ∈ edges) {root target : V} (path : body.Reachable root target) :
    site target ∈ (numericPrimalTreeStateProgram.run
      ((numberedBodyTreeDarts (body.numberedBodyTreeIncidence site edges)).map Prod.snd,site root)).2.1 :=
  numericPrimalTreeStateProgram_reaches_of_cut _ _ _ (body.numberedBodyTreeDarts_crosses site edges complete path)

end PlanarHom.MultiGraph.SelectedSubgraph
