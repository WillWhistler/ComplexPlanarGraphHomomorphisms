module

public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingCyclePairs
/-!
# Edge counts in a geometric alternating cycle

The tag on an alternating state specifies which perfect matching
supplies its labelled edge. Since a tagged factor contains equally many
states of each tag and carries each edge only once, every geometric
cycle contains equally many edges of the two matchings. Its edge count
is its support size and is twice either matching's cycle-edge count.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

variable {K : Type} {m e : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- A differing state's edge belongs to the first matching exactly
when its next-step tag is false. -/
theorem alternatingEdge_mem_first_iff_tag_false
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingEdge edges first second hfirst hsecond state.val ∈ first ↔
      state.val.2 = false := by
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · simp [alternatingEdge, perfectEdgeAtVertex_mem]
  · constructor
    · intro hmem
      have heq := eq_perfectEdgeAtVertex_of_mem_incident
        edges first hfirst vertex
        (perfectEdgeAtVertex edges second hsecond vertex) hmem
        (perfectEdgeAtVertex_incident edges second hsecond vertex)
      exact False.elim (hdiff heq.symm)
    · intro htag
      cases htag

/-- A differing state's edge belongs to the second matching exactly
when its next-step tag is true. -/
theorem alternatingEdge_mem_second_iff_tag_true
    (state : {state : Fin (2 * m) × Bool //
      DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingEdge edges first second hfirst hsecond state.val ∈ second ↔
      state.val.2 = true := by
  obtain ⟨⟨vertex, tag⟩, hdiff⟩ := state
  cases tag
  · constructor
    · intro hmem
      have heq := eq_perfectEdgeAtVertex_of_mem_incident
        edges second hsecond vertex
        (perfectEdgeAtVertex edges first hfirst vertex) hmem
        (perfectEdgeAtVertex_incident edges first hfirst vertex)
      exact False.elim (hdiff heq)
    · intro htag
      cases htag
  · simp [alternatingEdge, perfectEdgeAtVertex_mem]

/-- The first-matching edges of a factor are the image of its
false-tagged states. -/
theorem alternatingFactorEdges_first_eq_falseImage
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1}) :
    (alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ first) =
      (cycle.supportFinset.filter (fun state => state.val.2 = false)).image
        (fun state =>
          alternatingEdge edges first second hfirst hsecond state.val) := by
  ext row
  constructor
  · intro hrow
    obtain ⟨hfactor, hfirstRow⟩ := Finset.mem_filter.mp hrow
    obtain ⟨state, hstate, hlabel⟩ := Finset.mem_image.mp hfactor
    refine Finset.mem_image.mpr ⟨state, ?_, hlabel⟩
    exact Finset.mem_filter.mpr ⟨hstate,
      (alternatingEdge_mem_first_iff_tag_false
        edges first second hfirst hsecond state).mp (hlabel ▸ hfirstRow)⟩
  · intro hrow
    obtain ⟨state, hstate, hlabel⟩ := Finset.mem_image.mp hrow
    obtain ⟨hfactor, htag⟩ := Finset.mem_filter.mp hstate
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨state, hfactor, hlabel⟩
    · exact hlabel ▸
        (alternatingEdge_mem_first_iff_tag_false
          edges first second hfirst hsecond state).mpr htag

/-- The second-matching edges of a factor are the image of its
true-tagged states. -/
theorem alternatingFactorEdges_second_eq_trueImage
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1}) :
    (alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ second) =
      (cycle.supportFinset.filter (fun state => state.val.2 = true)).image
        (fun state =>
          alternatingEdge edges first second hfirst hsecond state.val) := by
  ext row
  constructor
  · intro hrow
    obtain ⟨hfactor, hsecondRow⟩ := Finset.mem_filter.mp hrow
    obtain ⟨state, hstate, hlabel⟩ := Finset.mem_image.mp hfactor
    refine Finset.mem_image.mpr ⟨state, ?_, hlabel⟩
    exact Finset.mem_filter.mpr ⟨hstate,
      (alternatingEdge_mem_second_iff_tag_true
        edges first second hfirst hsecond state).mp (hlabel ▸ hsecondRow)⟩
  · intro hrow
    obtain ⟨state, hstate, hlabel⟩ := Finset.mem_image.mp hrow
    obtain ⟨hfactor, htag⟩ := Finset.mem_filter.mp hstate
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨state, hfactor, hlabel⟩
    · exact hlabel ▸
        (alternatingEdge_mem_second_iff_tag_true
          edges first second hfirst hsecond state).mpr htag

/-- A tagged factor has as many labelled edges as states. -/
theorem alternatingFactorEdges_card_eq_support
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    (alternatingFactorEdges edges first second hfirst hsecond cycle).card =
      cycle.supportFinset.card := by
  unfold alternatingFactorEdges
  rw [Finset.card_image_iff.mpr]
  intro source hsource target htarget hrow
  exact alternatingEdge_injective_on_factor
    edges first second hfirst hsecond cycle hcycle
    hsource htarget hrow

/-- The two matching colours occupy equally many distinct labelled
edges of each factor. -/
theorem alternatingFactorEdges_balanced
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    ((alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ first)).card =
      ((alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ second)).card := by
  rw [alternatingFactorEdges_first_eq_falseImage,
    alternatingFactorEdges_second_eq_trueImage]
  have hinj := alternatingEdge_injective_on_factor
    edges first second hfirst hsecond cycle hcycle
  have hfirstCard :
      ((cycle.supportFinset.filter (fun state => state.val.2 = false)).image
        (fun state =>
          alternatingEdge edges first second hfirst hsecond state.val)).card =
        (cycle.supportFinset.filter (fun state => state.val.2 = false)).card := by
    rw [Finset.card_image_iff.mpr]
    intro source hsource target htarget hrow
    exact hinj (Finset.mem_filter.mp hsource).1
      (Finset.mem_filter.mp htarget).1 hrow
  have hsecondCard :
      ((cycle.supportFinset.filter (fun state => state.val.2 = true)).image
        (fun state =>
          alternatingEdge edges first second hfirst hsecond state.val)).card =
        (cycle.supportFinset.filter (fun state => state.val.2 = true)).card := by
    rw [Finset.card_image_iff.mpr]
    intro source hsource target htarget hrow
    exact hinj (Finset.mem_filter.mp hsource).1
      (Finset.mem_filter.mp htarget).1 hrow
  rw [hfirstCard, hsecondCard]
  exact alternatingDifference_factor_tag_balance
    edges first second hfirst hsecond cycle hcycle

/-- The edge count of a tagged factor is twice its number of
first-matching edges. -/
theorem alternatingFactorEdges_card_eq_two_mul_first
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep edges first second hfirst hsecond).cycleFactorsFinset) :
    (alternatingFactorEdges edges first second hfirst hsecond cycle).card =
      2 * ((alternatingFactorEdges edges first second hfirst hsecond cycle).filter
        (fun row => row ∈ first)).card := by
  rw [alternatingFactorEdges_card_eq_support edges first second
    hfirst hsecond cycle hcycle,
    alternatingFactorEdges_first_eq_falseImage]
  have hinj := alternatingEdge_injective_on_factor
    edges first second hfirst hsecond cycle hcycle
  have hfirstCard :
      ((cycle.supportFinset.filter (fun state => state.val.2 = false)).image
        (fun state =>
          alternatingEdge edges first second hfirst hsecond state.val)).card =
        (cycle.supportFinset.filter (fun state => state.val.2 = false)).card := by
    rw [Finset.card_image_iff.mpr]
    intro source hsource target htarget hrow
    exact hinj (Finset.mem_filter.mp hsource).1
      (Finset.mem_filter.mp htarget).1 hrow
  rw [hfirstCard]
  exact alternatingDifference_factor_card_eq_two_mul_first
    edges first second hfirst hsecond cycle hcycle

end
end SymPlGH.Algorithm.Pfaffian
