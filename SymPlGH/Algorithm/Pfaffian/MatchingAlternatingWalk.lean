module

public import SymPlGH.Algorithm.Pfaffian.MatchingSymmetricDifference

/-!
# Alternating walks of two labelled perfect matchings

The selected edge at each vertex gives a fixed-point-free involution on
vertices: traverse that edge to its other endpoint. For two matchings,
alternately traversing their selected edges is a permutation on vertices
tagged by which matching acts next. The tag retains the distinction
between two parallel edges with the same endpoints. Later planar sign
arguments can use its finite cycles as alternating closed walks.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Traverse a non-loop edge from one of its endpoints. -/
def Edge.otherEndpoint
    {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n) : Fin n :=
  if vertex = edge.source then edge.target else edge.source

/-- The other endpoint of an edge at an incident vertex is incident to the edge. -/
theorem Edge.otherEndpoint_incident
    {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n)
    (hincident : edge.Incident vertex) :
    edge.Incident (edge.otherEndpoint vertex) := by
  rcases hincident with hsource | htarget
  · simp [Edge.otherEndpoint, hsource, Edge.Incident]
  · have hnot : vertex ≠ edge.source := by
      intro heq
      exact edge.distinct (heq.symm.trans htarget)
    simp [Edge.otherEndpoint, hnot, Edge.Incident]

/-- The other endpoint of an edge at an incident vertex differs from that vertex. -/
theorem Edge.otherEndpoint_ne
    {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n)
    (hincident : edge.Incident vertex) :
    edge.otherEndpoint vertex ≠ vertex := by
  rcases hincident with hsource | htarget
  · simp [Edge.otherEndpoint, hsource, edge.distinct.symm]
  · simp [Edge.otherEndpoint, htarget, edge.distinct, edge.distinct.symm]

/-- Taking the other endpoint twice returns to the incident vertex. -/
theorem Edge.otherEndpoint_involutive_of_incident
    {K : Type} {n : ℕ}
    (edge : Edge K n) (vertex : Fin n)
    (hincident : edge.Incident vertex) :
    edge.otherEndpoint (edge.otherEndpoint vertex) = vertex := by
  rcases hincident with hsource | htarget
  · simp [Edge.otherEndpoint, hsource, edge.distinct.symm]
  · simp [Edge.otherEndpoint, htarget, edge.distinct.symm]

/-- Traverse the unique selected edge incident to a vertex. -/
def matchingMate
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) : Fin (2 * m) :=
  (edges (perfectEdgeAtVertex edges selected hperfect vertex)).otherEndpoint
    vertex

/-- Both endpoints of one selected edge choose that same edge in the
perfect matching. -/
theorem perfectEdgeAtVertex_matchingMate
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) :
    perfectEdgeAtVertex edges selected hperfect
      (matchingMate edges selected hperfect vertex) =
    perfectEdgeAtVertex edges selected hperfect vertex := by
  symm
  apply eq_perfectEdgeAtVertex_of_mem_incident
    edges selected hperfect
    (matchingMate edges selected hperfect vertex)
    (perfectEdgeAtVertex edges selected hperfect vertex)
    (perfectEdgeAtVertex_mem edges selected hperfect vertex)
  exact Edge.otherEndpoint_incident _ vertex
    (perfectEdgeAtVertex_incident edges selected hperfect vertex)

/-- The mate map of a perfect selection is an involution. -/
theorem matchingMate_involutive
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Function.Involutive (matchingMate edges selected hperfect) := by
  intro vertex
  change (edges (perfectEdgeAtVertex edges selected hperfect
      (matchingMate edges selected hperfect vertex))).otherEndpoint
      (matchingMate edges selected hperfect vertex) = vertex
  rw [perfectEdgeAtVertex_matchingMate]
  exact Edge.otherEndpoint_involutive_of_incident _ vertex
    (perfectEdgeAtVertex_incident edges selected hperfect vertex)

/-- The mate of a vertex under a perfect selection is a different vertex. -/
theorem matchingMate_ne
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) :
    matchingMate edges selected hperfect vertex ≠ vertex :=
  Edge.otherEndpoint_ne _ vertex
    (perfectEdgeAtVertex_incident edges selected hperfect vertex)

/-- The matching acts on vertices by a fixed-point-free involution. -/
def matchingMatePerm
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected) :
    Equiv.Perm (Fin (2 * m)) where
  toFun := matchingMate edges selected hperfect
  invFun := matchingMate edges selected hperfect
  left_inv := matchingMate_involutive edges selected hperfect
  right_inv := matchingMate_involutive edges selected hperfect

/-- The mate permutation of a perfect matching sends a vertex to its mate. -/
@[simp] theorem matchingMatePerm_apply
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) :
    matchingMatePerm edges selected hperfect vertex =
      matchingMate edges selected hperfect vertex :=
  rfl

/-- The two perfect matchings choose different labelled edges at this
vertex. This detects a two-edge parallel cycle even when both edges
have the same other endpoint. -/
def DiffersAt
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) : Prop :=
  perfectEdgeAtVertex edges first hfirst vertex ≠
    perfectEdgeAtVertex edges second hsecond vertex

/-- Traversing the first matching preserves the set of vertices where
the two matching edge labels differ. -/
theorem differsAt_matchingMate_first
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m))
    (hdiff : DiffersAt edges first second hfirst hsecond vertex) :
    DiffersAt edges first second hfirst hsecond
      (matchingMate edges first hfirst vertex) := by
  intro hequal
  let row := perfectEdgeAtVertex edges first hfirst vertex
  let mate := matchingMate edges first hfirst vertex
  have hfirstMate : perfectEdgeAtVertex edges first hfirst mate = row :=
    perfectEdgeAtVertex_matchingMate edges first hfirst vertex
  have hsecondMate : perfectEdgeAtVertex edges second hsecond mate = row :=
    hequal.symm.trans hfirstMate
  have hrowSecond : row ∈ second := by
    rw [← hsecondMate]
    exact perfectEdgeAtVertex_mem edges second hsecond mate
  have hrowAtVertex := eq_perfectEdgeAtVertex_of_mem_incident
    edges second hsecond vertex row hrowSecond
    (perfectEdgeAtVertex_incident edges first hfirst vertex)
  exact hdiff hrowAtVertex

/-- If two perfect matchings differ at a vertex, they also differ at its mate in the second
    matching. -/
theorem differsAt_matchingMate_second
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m))
    (hdiff : DiffersAt edges first second hfirst hsecond vertex) :
    DiffersAt edges first second hfirst hsecond
      (matchingMate edges second hsecond vertex) := by
  have hswapped : DiffersAt edges second first hsecond hfirst vertex :=
    Ne.symm hdiff
  exact Ne.symm (differsAt_matchingMate_first
    edges second first hsecond hfirst vertex hswapped)

/-- The two matchings differ at the first-matching mate of a vertex exactly when they differ at the
    vertex. -/
theorem differsAt_matchingMate_first_iff
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) :
    DiffersAt edges first second hfirst hsecond
        (matchingMate edges first hfirst vertex) ↔
      DiffersAt edges first second hfirst hsecond vertex := by
  constructor
  · intro h
    have h' := differsAt_matchingMate_first edges first second
      hfirst hsecond (matchingMate edges first hfirst vertex) h
    simpa [matchingMate_involutive edges first hfirst vertex] using h'
  · exact differsAt_matchingMate_first edges first second
      hfirst hsecond vertex

/-- The two matchings differ at the second-matching mate of a vertex exactly when they differ at
    the vertex. -/
theorem differsAt_matchingMate_second_iff
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) :
    DiffersAt edges first second hfirst hsecond
        (matchingMate edges second hsecond vertex) ↔
      DiffersAt edges first second hfirst hsecond vertex := by
  constructor
  · intro h
    have h' := differsAt_matchingMate_second edges first second
      hfirst hsecond (matchingMate edges second hsecond vertex) h
    simpa [matchingMate_involutive edges second hsecond vertex] using h'
  · exact differsAt_matchingMate_second edges first second
      hfirst hsecond vertex

/-- One step follows the selected edge of the matching named by the
Boolean tag and changes the tag. Its inverse follows the matching
associated to the tag *after* the step. -/
def alternatingStep
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Equiv.Perm (Fin (2 * m) × Bool) where
  toFun := fun state =>
    if state.2 then
      (matchingMate edges second hsecond state.1, false)
    else
      (matchingMate edges first hfirst state.1, true)
  invFun := fun state =>
    if state.2 then
      (matchingMate edges first hfirst state.1, false)
    else
      (matchingMate edges second hsecond state.1, true)
  left_inv := by
    rintro ⟨vertex, tag⟩
    cases tag
    · simpa using matchingMate_involutive edges first hfirst vertex
    · simpa using matchingMate_involutive edges second hsecond vertex
  right_inv := by
    rintro ⟨vertex, tag⟩
    cases tag
    · simpa using matchingMate_involutive edges second hsecond vertex
    · simpa using matchingMate_involutive edges first hfirst vertex

/-- An alternating step tagged `false` moves to the mate in the first matching and switches the tag
    to `true`. -/
@[simp] theorem alternatingStep_false
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) :
    alternatingStep edges first second hfirst hsecond
      (vertex, false) =
      (matchingMate edges first hfirst vertex, true) := rfl

/-- An alternating step tagged `true` moves to the mate in the second matching and switches the tag
    to `false`. -/
@[simp] theorem alternatingStep_true
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) :
    alternatingStep edges first second hfirst hsecond
      (vertex, true) =
      (matchingMate edges second hsecond vertex, false) := rfl

/-- Restrict alternating walks to vertices at which the matchings
choose different edge labels. Shared edges disappear; distinct parallel
edges remain as two-edge alternating cycles. -/
def alternatingDifferenceStep
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second) :
    Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1} :=
  (alternatingStep edges first second hfirst hsecond).subtypePerm
    (by
      rintro ⟨vertex, tag⟩
      cases tag
      · simpa using differsAt_matchingMate_first_iff
          edges first second hfirst hsecond vertex
      · simpa using differsAt_matchingMate_second_iff
          edges first second hfirst hsecond vertex)

/-- The edge traversed by a tagged alternating step. -/
def alternatingEdge
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) : Fin e :=
  if state.2 then
    perfectEdgeAtVertex edges second hsecond state.1
  else
    perfectEdgeAtVertex edges first hfirst state.1

/-- Every edge traversed from a differing vertex belongs to the
symmetric difference. -/
theorem alternatingEdge_mem_symmDiff
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool)
    (hdiff : DiffersAt edges first second hfirst hsecond state.1) :
    alternatingEdge edges first second hfirst hsecond state ∈
      first ∆ second := by
  cases state with
  | mk vertex tag =>
      cases tag
      · apply (mem_symmDiff_incident_iff edges first second
          hfirst hsecond vertex
          (perfectEdgeAtVertex edges first hfirst vertex)
          (perfectEdgeAtVertex_incident edges first hfirst vertex)).mpr
        exact ⟨hdiff, Or.inl rfl⟩
      · apply (mem_symmDiff_incident_iff edges first second
          hfirst hsecond vertex
          (perfectEdgeAtVertex edges second hsecond vertex)
          (perfectEdgeAtVertex_incident edges second hsecond vertex)).mpr
        exact ⟨hdiff, Or.inr rfl⟩

/-- Every edge of the symmetric difference occurs as a labelled step,
starting at its source endpoint. -/
theorem symmDiff_edge_has_alternatingState
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (row : Fin e) (hrow : row ∈ first ∆ second) :
    ∃ state : {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1},
      alternatingEdge edges first second hfirst hsecond state.val = row := by
  have hincident : (edges row).Incident (edges row).source := Or.inl rfl
  obtain ⟨hdiff, hchoice⟩ :=
    (mem_symmDiff_incident_iff edges first second hfirst hsecond
      (edges row).source row hincident).mp hrow
  rcases hchoice with hfirstRow | hsecondRow
  · exact ⟨⟨((edges row).source, false), hdiff⟩, hfirstRow.symm⟩
  · exact ⟨⟨((edges row).source, true), hdiff⟩, hsecondRow.symm⟩

/-- Every step toggles which matching acts next. -/
@[simp] theorem alternatingStep_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) :
    (alternatingStep edges first second hfirst hsecond state).2 =
      !state.2 := by
  rcases state with ⟨vertex, tag⟩
  cases tag <;> rfl

/-- The step crosses the labelled edge selected by its tag. -/
theorem alternatingStep_vertex
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) :
    (alternatingStep edges first second hfirst hsecond state).1 =
      Edge.otherEndpoint
        (edges (alternatingEdge edges first second hfirst hsecond state))
        state.1 := by
  rcases state with ⟨vertex, tag⟩
  cases tag <;> rfl

/-- The alternating edge chosen at a vertex is incident to that vertex. -/
theorem alternatingEdge_incident_start
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) :
    Edge.Incident
      (edges (alternatingEdge edges first second hfirst hsecond state))
      state.1 := by
  rcases state with ⟨vertex, tag⟩
  cases tag
  · exact perfectEdgeAtVertex_incident edges first hfirst vertex
  · exact perfectEdgeAtVertex_incident edges second hsecond vertex

/-- Two alternating steps return to the original tag. -/
theorem alternatingStep_two_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) :
    (((alternatingStep edges first second hfirst hsecond) ^ 2)
      state).2 = state.2 := by
  rw [pow_two, Equiv.Perm.mul_apply,
    alternatingStep_tag, alternatingStep_tag]
  cases state.2 <;> rfl

/-- Every alternating walk returns to its starting tag after an even
number of steps. -/
theorem alternatingStep_even_tag
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) (count : ℕ) :
    (((alternatingStep edges first second hfirst hsecond) ^
        (2 * count)) state).2 = state.2 := by
  induction count with
  | zero => simp
  | succ count ih =>
      have hcount : 2 * (count + 1) = 2 + 2 * count := by omega
      rw [hcount, pow_add, Equiv.Perm.mul_apply,
        alternatingStep_two_tag]
      exact ih

/-- An odd number of alternating steps cannot close a walk: its
matching tag has changed. -/
theorem alternatingStep_odd_ne_self
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) (count : ℕ) :
    ((alternatingStep edges first second hfirst hsecond) ^
      (2 * count + 1)) state ≠ state := by
  intro hclosed
  have htag := congrArg Prod.snd hclosed
  rw [show 2 * count + 1 = 1 + 2 * count by omega,
    pow_add, Equiv.Perm.mul_apply, pow_one,
    alternatingStep_tag,
    alternatingStep_even_tag] at htag
  have hnot : (!state.2) ≠ state.2 := by
    cases h : state.2 <;> simp
  exact hnot htag

/-- The return time of an alternating walk is even. This statement
applies to any return time, rather than only to the global order of the
permutation. -/
theorem alternatingStep_closed_even
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : Fin (2 * m) × Bool) (count : ℕ)
    (hclosed : ((alternatingStep edges first second hfirst hsecond) ^
      count) state = state) : Even count := by
  obtain ⟨half, hcount | hcount⟩ := Nat.even_or_odd' count
  · exact ⟨half, by omega⟩
  · exact False.elim <| alternatingStep_odd_ne_self
      edges first second hfirst hsecond state half (hcount ▸ hclosed)

/-- The restriction to differing vertices inherits even return times.
Its orbits traverse only edges in the symmetric difference. -/
theorem alternatingDifferenceStep_closed_even
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1})
    (count : ℕ)
    (hclosed : ((alternatingDifferenceStep edges first second
      hfirst hsecond) ^ count) state = state) : Even count := by
  apply alternatingStep_closed_even edges first second hfirst hsecond
    state.val count
  have hval := congrArg Subtype.val hclosed
  simpa only [alternatingDifferenceStep, Equiv.Perm.subtypePerm_pow,
    Equiv.Perm.subtypePerm_apply] using hval

end
end SymPlGH.Algorithm.Pfaffian
