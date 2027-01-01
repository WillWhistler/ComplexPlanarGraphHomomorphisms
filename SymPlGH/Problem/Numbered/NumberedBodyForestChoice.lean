module

public import SymPlGH.Problem.Numbered.NumberedBodyNextEdit
public import SymPlGH.Problem.Numbered.NumberedBodyRotationRead

/-!
# Select a fresh original branch from the measured roster

The numbered scan only uses the current open ports and the selected
forest names. While some original forest edge is uncontracted, the
first returned name runs from the current component to a fresh owner.
-/

@[expose] public section

namespace SymPlGH

open Set PlanarHom PlanarHom.MultiGraph Kasteleyn
open PlanarityLRRealization SymPlGH.Source Relation

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]

/-- The first selected occurrence seen by the numeric scan is a
legal original branch. Connectivity guarantees that one is exposed. -/
theorem numbered_body_forest_choice (number : E ↪ ℕ) (T part : SelectedSubgraph G)
    (selected : List E) (selection : ∀ e, e ∈ selected ↔ e ∈ T.edges)
    (acyclic : NamedEdgeForest G.src G.dst T.edges) (within : part.edges ⊆ T.edges)
    (connected : ∀ v ∈ part.vertices, ∀ w ∈ part.vertices, part.Reachable v w)
    (root : V) (rootLive : root ∈ part.vertices)
    (spans : ∀ v ∈ T.vertices, T.Reachable root v)
    (word : List (Dart E))
    (ports : ∀ d, d ∈ word ↔ (G.dartPair d).1 ∈ part.vertices ∧ d.1 ∉ part.edges)
    (unfinished : ¬ T.edges ⊆ part.edges) :
    ∃ d ∈ word, d.1 ∈ T.edges ∧ (G.dartPair d).1 ∈ part.vertices ∧ (G.dartPair d).2 ∉ part.vertices ∧
      (numberedBodyForestPorts (selected.map number,word.map (bodyPortNumber number))).head? =
        some (bodyPortNumber number d) := by
  have visible : ∃ d ∈ word, d.1 ∈ selected := by
    by_contra! none
    have already (d : Dart E) (selectedD : d.1 ∈ T.edges) (atTail : (G.dartPair d).1 ∈ part.vertices) :
        d.1 ∈ part.edges := by
      by_contra notThere
      exact none d ((ports d).mpr ⟨atTail,notThere⟩) ((selection d.1).mpr selectedD)
    have follows {u v : V} (route : T.Reachable u v) : u ∈ part.vertices → v ∈ part.vertices := by
      induction route with
      | refl _ _ => exact id
      | forward e he => exact fun first => part.target_mem e (already (e,true) he first)
      | backward e he => exact fun first => part.source_mem e (already (e,false) he first)
      | trans _ _ ihBefore ihAfter => exact ihAfter ∘ ihBefore
    have closed (v : V) (live : v ∈ T.vertices) : v ∈ part.vertices := follows (spans v live) rootLive
    apply unfinished
    intro e there
    exact already (e,true) there (closed (G.src e) (T.source_mem e there))
  let active := word.filter (fun d => decide (d.1 ∈ selected))
  have more : active ≠ [] := by
    obtain ⟨d,present,chosen⟩ := visible
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨present,decide_eq_true chosen⟩)
  obtain ⟨d,tail,order⟩ := List.exists_cons_of_ne_nil more
  have head : d ∈ active := order.symm ▸ List.mem_cons_self ..
  have first := List.mem_filter.mp head
  have chosen := (selection d.1).mp (of_decide_eq_true first.2)
  have start := (ports d).mp first.1
  have fresh : (G.dartPair d).2 ∉ part.vertices := by
    intro here
    apply acyclic d.1 chosen
    have path := (part.reachable_iff_namedEdgeConnected start.1).mp
      (connected _ start.1 _ here)
    have limited : part.edges ⊆ T.edges \ {d.1} := fun e live =>
      ⟨within live,fun same => start.2 ((mem_singleton_iff.mp same) ▸ live)⟩
    have tested := namedEdgeConnected_mono G.src G.dst limited _ _ path
    rcases d with ⟨e,s⟩
    cases s
    · exact EqvGen.symm _ _ tested
    · exact tested
  refine ⟨d,first.1,chosen,start.1,fresh,?_⟩
  rw [numberedBodyForestPorts_map]
  change (active.map (bodyPortNumber number)).head? = _
  rw [order]
  rfl

omit [DecidableEq E] in
/-- The next paid instruction uses the same named connector as the
certified selected branch. -/
theorem numberedNextBodyGraft_at_choice (number : E ↪ ℕ) (d : Dart E)
    (selected : List E) (table : List (List ℕ)) (word : List (Dart E))
    (choice : (numberedBodyForestPorts (selected.map number,word.map (bodyPortNumber number))).head? =
      some (bodyPortNumber number d)) :
    numberedNextBodyGraft ((selected.map number,table),word.map (bodyPortNumber number)) =
      numberedBodyGraft (word.map (bodyPortNumber number),table,bodyPortNumber number d) := by
  obtain ⟨rest,first⟩ := List.head?_eq_some_iff.mp choice
  simp [numberedNextBodyGraft,first]


variable {D : PlaneDrawing G} {U : V → Set Plane} {R : E → Set Plane}
  {plate : ∀ v, PlaneDrawing.ExactDrawingVertexDisk D v (U v)}
  {strip : ∀ e, PlaneDrawing.ExactDrawingEdgeStrip plate e (R e)}

/-- The deterministic paid step writes the measured branch that
started at its selected old connector, in the original row order. -/
theorem writeBodyRoster_numberedNextBodyGraft_of_measured
    (number : E ↪ ℕ) (original : RotationRows G) (vertices : List V) (unique : vertices.Nodup)
    (selected : List E) {d : Dart E} {child : List (Dart E)}
    (ownerLive : (G.dartPair d).2 ∈ vertices)
    (branch : PlaneDrawing.OriginalRibbonBranch plate strip d child)
    (direction : ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm)
    (front back : List (Dart E)) (distinct : (front ++ d :: back).Nodup)
    (choice : (numberedBodyForestPorts (selected.map number,(front ++ d :: back).map (bodyPortNumber number))).head? =
      some (bodyPortNumber number d)) :
    let row := (front ++ d :: back).map (bodyPortNumber number)
    let context := (selected.map number,numberedBodyRotations number original vertices)
    writeBodyRoster (row,numberedNextBodyGraft (context,row)) = (front ++ (child ++ back)).map (bodyPortNumber number) := by
  dsimp only
  rw [numberedNextBodyGraft_at_choice number d selected _ _ choice]
  exact writeBodyRoster_numberedBodyGraft_of_measured number original vertices unique ownerLive branch direction
    front back distinct

end SymPlGH
