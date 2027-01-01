module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphWalkConnectivity
/-!
# Bounded path search in a finite labelled multigraph

Starting at a root, one round scans all labelled edges for each vertex
without a path and attaches the first path found through a neighbour.
The table stores explicit `EdgeWalk` certificates. Repeating the round
once per vertex reaches its entire connected component. This construction
is finite and needs only decidable equality on the vertex type.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

universe u v
variable {V : Type u} {E : Type v}
variable {source target : E → V}

/-- An optional certified path from one root to every vertex. -/
abbrev PathTable (source target : E → V) (root : V) :=
  (vertex : V) → Option (EdgeWalk source target root vertex)

/-- Only the root is reached initially. -/
def initialPathTable [DecidableEq V]
    (source target : E → V) (root : V) :
    PathTable source target root :=
  fun vertex =>
    if h : vertex = root then
      some (by subst vertex; exact .nil root)
    else none

/-- Extend a known path across one incident labelled edge. -/
def edgePathCandidate [DecidableEq V]
    (source target : E → V) (root : V)
    (table : PathTable source target root)
    (vertex : V) (row : E) :
    Option (EdgeWalk source target root vertex) :=
  if htarget : target row = vertex then
    (table (source row)).map
      (fun walk => .snoc walk row (Or.inl ⟨rfl, htarget⟩))
  else if hsource : source row = vertex then
    (table (target row)).map
      (fun walk => .snoc walk row (Or.inr ⟨rfl, hsource⟩))
  else none

/-- One simultaneous scan over all edge labels for each unreached
vertex; old paths are retained. -/
def pathTableRound [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) :
    PathTable source target root :=
  fun vertex =>
    match table vertex with
    | some walk => some walk
    | none => List.findSome?
        (edgePathCandidate source target root table vertex)
        rows

/-- The path table after a fixed number of simultaneous rounds. -/
def pathTableAt [DecidableEq V]
    (source target : E → V) (rows : List E)
    (root : V) (rounds : ℕ) :
    PathTable source target root :=
  (pathTableRound source target rows root)^[rounds]
    (initialPathTable source target root)

/-- Vertices with a certified path in the table. -/
def pathTableReached [Fintype V] {root : V}
    (table : PathTable source target root) : Finset V :=
  Finset.univ.filter (fun vertex => (table vertex).isSome)

/-- A vertex is reached in a path table exactly when the table has an entry for it. -/
@[simp] theorem mem_pathTableReached [Fintype V] {root : V}
    (table : PathTable source target root) (vertex : V) :
    vertex ∈ pathTableReached table ↔ (table vertex).isSome := by
  simp [pathTableReached]

/-- The root is reached in the initial path table. -/
theorem root_mem_initialPathTable [Fintype V] [DecidableEq V]
    (source target : E → V) (root : V) :
    root ∈ pathTableReached (initialPathTable source target root) := by
  simp [initialPathTable]

/-- One round of the path search keeps every entry already in the table. -/
theorem pathTableRound_preserves [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) (vertex : V)
    (walk : EdgeWalk source target root vertex)
    (hwalk : table vertex = some walk) :
    pathTableRound source target rows root table vertex = some walk := by
  simp [pathTableRound, hwalk]

/-- One round never forgets a reached vertex. -/
theorem pathTableReached_subset_round
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) :
    pathTableReached table ⊆
      pathTableReached (pathTableRound source target rows root table) := by
  intro vertex hvertex
  rw [mem_pathTableReached] at hvertex ⊢
  cases h : table vertex with
  | none => simp [h] at hvertex
  | some walk =>
      simp [pathTableRound_preserves source target rows root
        table vertex walk h]

/-- A scan reaches the far endpoint of every listed edge whose near
endpoint already has a path. -/
theorem pathTableRound_reaches_target
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) (row : E)
    (hrow : row ∈ rows)
    (hsource : source row ∈ pathTableReached table) :
    target row ∈
      pathTableReached (pathTableRound source target rows root table) := by
  rw [mem_pathTableReached] at hsource ⊢
  cases hnear : table (source row) with
  | none => simp [hnear] at hsource
  | some walk =>
      cases hfar : table (target row) with
      | some old =>
          simp [pathTableRound_preserves source target rows root table
            (target row) old hfar]
      | none =>
          simp only [pathTableRound, hfar]
          cases hfound : List.findSome?
              (edgePathCandidate source target root table (target row))
              rows with
          | some found => simp
          | none =>
              have hcandidate :=
                (List.findSome?_eq_none_iff.mp hfound) row hrow
              simp [edgePathCandidate, hnear] at hcandidate

/-- A scan also reaches the near endpoint from the far endpoint. -/
theorem pathTableRound_reaches_source
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) (row : E)
    (hrow : row ∈ rows)
    (htarget : target row ∈ pathTableReached table) :
    source row ∈
      pathTableReached (pathTableRound source target rows root table) := by
  rw [mem_pathTableReached] at htarget ⊢
  cases hnear : table (target row) with
  | none => simp [hnear] at htarget
  | some walk =>
      cases hfar : table (source row) with
      | some old =>
          simp [pathTableRound_preserves source target rows root table
            (source row) old hfar]
      | none =>
          simp only [pathTableRound, hfar]
          cases hfound : List.findSome?
              (edgePathCandidate source target root table (source row))
              rows with
          | some found => simp
          | none =>
              have hcandidate :=
                (List.findSome?_eq_none_iff.mp hfound) row hrow
              by_cases hloop : target row = source row
              · rw [hloop, hfar] at htarget
                cases htarget
              · simp [edgePathCandidate, hloop, hnear] at hcandidate

/-- If a scan reaches no new vertices, it leaves the entire table
unchanged, since previously stored paths are never replaced. -/
theorem pathTableRound_eq_of_reached_eq
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root)
    (hstable : pathTableReached
        (pathTableRound source target rows root table) =
      pathTableReached table) :
    pathTableRound source target rows root table = table := by
  funext vertex
  cases htable : table vertex with
  | some walk =>
      exact pathTableRound_preserves source target rows root
        table vertex walk htable
  | none =>
      cases hround : pathTableRound source target rows root table vertex with
      | none => rfl
      | some walk =>
          have hmem : vertex ∈ pathTableReached
              (pathTableRound source target rows root table) := by
            simp [mem_pathTableReached, hround]
          rw [hstable] at hmem
          simp [mem_pathTableReached, htable] at hmem

/-- The next path table is one scan of the current table. -/
theorem pathTableAt_succ [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (rounds : ℕ) :
    pathTableAt source target rows root (rounds + 1) =
      pathTableRound source target rows root
        (pathTableAt source target rows root rounds) := by
  simp [pathTableAt, Function.iterate_succ_apply']

/-- Once a table is fixed by a round, all later rounds agree with it. -/
theorem pathTableAt_eq_of_fixed [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (rounds extra : ℕ)
    (hfixed : pathTableRound source target rows root
        (pathTableAt source target rows root rounds) =
      pathTableAt source target rows root rounds) :
    pathTableAt source target rows root (rounds + extra) =
      pathTableAt source target rows root rounds := by
  unfold pathTableAt at *
  rw [show rounds + extra = extra + rounds by omega,
    Function.iterate_add_apply]
  exact Function.iterate_fixed hfixed extra

/-- Starting from one reached root, at most `card V` rounds suffice
for the reached set to stop growing. -/
theorem pathTableReached_stable_at_card
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V) :
    pathTableReached (pathTableAt source target rows root
        (Fintype.card V + 1)) =
      pathTableReached (pathTableAt source target rows root
        (Fintype.card V)) := by
  let reached : ℕ → Finset V :=
    fun rounds => pathTableReached
      (pathTableAt source target rows root rounds)
  have hmono (rounds : ℕ) :
      reached rounds ⊆ reached (rounds + 1) := by
    change pathTableReached _ ⊆ pathTableReached _
    rw [pathTableAt_succ]
    exact pathTableReached_subset_round source target rows root _
  by_contra hlast
  have hstrict : ∀ rounds, rounds ≤ Fintype.card V →
      reached rounds ⊂ reached (rounds + 1) := by
    intro rounds hrounds
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨hmono rounds, ?_⟩
    intro hequal
    have hfixed : pathTableRound source target rows root
        (pathTableAt source target rows root rounds) =
      pathTableAt source target rows root rounds := by
      apply pathTableRound_eq_of_reached_eq
      simpa only [reached, pathTableAt_succ] using hequal.symm
    have hfirst := pathTableAt_eq_of_fixed source target rows root
      rounds (Fintype.card V - rounds) hfixed
    have hsecond := pathTableAt_eq_of_fixed source target rows root
      rounds (Fintype.card V + 1 - rounds) hfixed
    have hsum : rounds + (Fintype.card V - rounds) =
        Fintype.card V := by omega
    have hsumNext : rounds + (Fintype.card V + 1 - rounds) =
        Fintype.card V + 1 := by omega
    rw [hsum] at hfirst
    rw [hsumNext] at hsecond
    apply hlast
    change pathTableReached _ = pathTableReached _
    rw [hfirst, hsecond]
  have hcard : ∀ rounds, rounds ≤ Fintype.card V →
      rounds + 1 ≤ (reached rounds).card := by
    intro rounds hrounds
    induction rounds with
    | zero =>
        have hroot : root ∈ reached 0 := by
          exact root_mem_initialPathTable source target root
        have hpositive : 0 < (reached 0).card :=
          Finset.card_pos.mpr ⟨root, hroot⟩
        omega
    | succ previous ih =>
        have hprev : previous ≤ Fintype.card V := by omega
        have hsmall := ih hprev
        have hgrow := Finset.card_lt_card (hstrict previous hprev)
        omega
  have hlarge := hcard (Fintype.card V) (le_refl _)
  have hupper : (reached (Fintype.card V)).card ≤
      Fintype.card V := by
    exact Finset.card_le_univ _
  omega

/-- The root keeps its initial path through every scan. -/
theorem root_mem_pathTableAt
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (rounds : ℕ) :
    root ∈ pathTableReached
      (pathTableAt source target rows root rounds) := by
  induction rounds with
  | zero =>
      exact root_mem_initialPathTable source target root
  | succ previous ih =>
      rw [pathTableAt_succ]
      exact pathTableReached_subset_round
        source target rows root _ ih

/-- The table after `card V` rounds is closed under every listed edge
in its forward direction. -/
theorem pathTableAt_closed_target
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (row : E) (hrow : row ∈ rows)
    (hsource : source row ∈ pathTableReached
      (pathTableAt source target rows root (Fintype.card V))) :
    target row ∈ pathTableReached
      (pathTableAt source target rows root (Fintype.card V)) := by
  have hnext := pathTableRound_reaches_target source target
    rows root (pathTableAt source target rows root (Fintype.card V))
      row hrow hsource
  rw [← pathTableAt_succ] at hnext
  rw [pathTableReached_stable_at_card] at hnext
  exact hnext

/-- The same table is closed under every listed edge in reverse. -/
theorem pathTableAt_closed_source
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (row : E) (hrow : row ∈ rows)
    (htarget : target row ∈ pathTableReached
      (pathTableAt source target rows root (Fintype.card V))) :
    source row ∈ pathTableReached
      (pathTableAt source target rows root (Fintype.card V)) := by
  have hnext := pathTableRound_reaches_source source target
    rows root (pathTableAt source target rows root (Fintype.card V))
      row hrow htarget
  rw [← pathTableAt_succ] at hnext
  rw [pathTableReached_stable_at_card] at hnext
  exact hnext

/-- Every vertex connected to the root has an explicit certified
walk in the bounded path table. -/
theorem pathTableAt_complete
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E)
    (hrows : ∀ row : E, row ∈ rows)
    (root vertex : V)
    (hconnected : Relation.EqvGen
      (EndpointStep source target) root vertex) :
    ∃ walk : EdgeWalk source target root vertex,
      pathTableAt source target rows root (Fintype.card V)
        vertex = some walk := by
  let reached : Finset V := pathTableReached
    (pathTableAt source target rows root (Fintype.card V))
  have hsame : ∀ first last : V,
      Relation.EqvGen (EndpointStep source target) first last →
        (first ∈ reached ↔ last ∈ reached) := by
    intro first last hconnection
    induction hconnection with
    | rel first last hstep =>
        obtain ⟨row, hsource, htarget⟩ := hstep
        subst first
        subst last
        exact ⟨pathTableAt_closed_target source target rows root
            row (hrows row),
          pathTableAt_closed_source source target rows root
            row (hrows row)⟩
    | refl vertex => exact Iff.rfl
    | symm first last _ ih => exact ih.symm
    | trans first middle last _ _ ihFirst ihLast =>
        exact ihFirst.trans ihLast
  have hroot : root ∈ reached :=
    root_mem_pathTableAt source target rows root (Fintype.card V)
  have hvertex : vertex ∈ reached :=
    (hsame root vertex hconnected).mp hroot
  cases hwalk : pathTableAt source target rows root
      (Fintype.card V) vertex with
  | none =>
      simp [reached, mem_pathTableReached, hwalk] at hvertex
  | some walk => exact ⟨walk, rfl⟩

/-- The bounded table finds a path exactly when the target vertex is
connected to the root in the labelled multigraph. -/
theorem pathTableAt_isSome_iff_connected
    [Fintype V] [DecidableEq V]
    (source target : E → V) (rows : List E)
    (hrows : ∀ row : E, row ∈ rows)
    (root vertex : V) :
    (pathTableAt source target rows root (Fintype.card V)
      vertex).isSome ↔
      Relation.EqvGen (EndpointStep source target) root vertex := by
  constructor
  · intro hsome
    cases hwalk : pathTableAt source target rows root
        (Fintype.card V) vertex with
    | none => simp [hwalk] at hsome
    | some walk => exact walk.eqvGen
  · intro hconnected
    obtain ⟨walk, hwalk⟩ := pathTableAt_complete
      source target rows hrows root vertex hconnected
    simp [hwalk]

end SymPlGH.Algorithm.Pfaffian
