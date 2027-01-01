module

public import SymPlGH.Problem.CaiChen.CaiChenUnionExpandedFrameProgram
public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Correctness of the expanded union frame

The original constituent rows witness nonemptiness. For every
co-prefix pair in the union, an original row at its first value is
available; an anchored extension at its second value then supplies
the required pair of rows. Preservation of the union is required
for this extension, separately from preservation of its summands.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev State_caiChenUnionExpandedFrameSemantic (d : ℕ) :=
  List Unit × List (List (Fin d))

private theorem anchor_mem_of_state
    {d : ℕ} (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (state : State_caiChenUnionExpandedFrameSemantic d) (hstate : state ∈ states)
    (row : List (Fin d)) (hrow : row ∈ state.2) :
    row ∈ states.flatMap (·.2) := by
  exact List.mem_flatMap.mpr
    ⟨state, hstate, hrow⟩

private theorem anchor_mem_expanded
    {d : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (row : List (Fin d))
    (hrow : row ∈ states.flatMap (·.2)) :
    row ∈ unionExpandedFrameRows d fallback operation
      markers states := by
  exact List.mem_append.mpr (Or.inl hrow)

private theorem candidate_mem
    {d : ℕ} (markers : List Unit)
    (anchors : List (List (Fin d)))
    (index : ℕ) (hindex : index < markers.length)
    (anchor : List (Fin d)) (hanchor : anchor ∈ anchors)
    (value : Fin d) :
    ((index, anchor), value) ∈
      unionAnchorCandidates d markers anchors := by
  simp [unionAnchorCandidates, List.mem_flatMap,
    hindex, hanchor]

private theorem candidate_anchor_mem
    {d : ℕ} (markers : List Unit)
    (anchors : List (List (Fin d)))
    (index : ℕ) (anchor : List (Fin d))
    (value : Fin d)
    (hcandidate : ((index, anchor), value) ∈
      unionAnchorCandidates d markers anchors) :
    anchor ∈ anchors := by
  simp only [unionAnchorCandidates, List.mem_flatMap,
    List.mem_map] at hcandidate
  obtain ⟨key, hkey, value', _, heq⟩ := hcandidate
  obtain ⟨coordinate, _, row, hrow, hkeyEq⟩ := hkey
  cases heq
  cases hkeyEq
  exact hrow

private theorem extension_mem_expanded
    {d : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (index : ℕ) (hindex : index < markers.length)
    (anchor : List (Fin d))
    (hanchor : anchor ∈ states.flatMap (·.2))
    (value : Fin d) (row : List (Fin d))
    (hquery :
      (unionAnchorExtensionProgram d fallback operation).run
        (((index, anchor), value), states) = some row) :
    row ∈ unionExpandedFrameRows d fallback operation
      markers states := by
  apply List.mem_append.mpr
  right
  apply List.mem_filterMap.mpr
  refine ⟨some row, ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨((index, anchor), value),
    candidate_mem markers (states.flatMap (·.2))
      index hindex anchor hanchor value, hquery⟩

/-- A printed child row has the requested coordinate and the
anchor's earlier prefix. -/
private theorem child_row_fields
    {d n : ℕ} (fallback : Fin d)
    (anchor : Fin n → Fin d)
    (index : Fin n) (value : Fin d)
    (row : List (Fin d)) (hlen : row.length = n)
    (hchild : row.take (index.val + 1) =
      (List.ofFn anchor).take index.val ++ [value]) :
    (malTsevRowTuple fallback n row) index = value ∧
      ∀ earlier : Fin n, earlier < index →
        (malTsevRowTuple fallback n row) earlier =
          anchor earlier := by
  let tuple := malTsevRowTuple fallback n row
  have hprinted : List.ofFn tuple = row :=
    malTsevRowTuple_ofFn fallback row hlen
  have htyped : (List.ofFn tuple).take (index.val + 1) =
      (List.ofFn anchor).take index.val ++ [value] := by
    rw [hprinted]
    exact hchild
  let pre := (List.ofFn anchor).take index.val
  have hpreLength : pre.length = index.val := by
    simp [pre, index.isLt.le]
  have hpre : (List.ofFn tuple).take index.val = pre := by
    have htaken := congrArg (List.take index.val) htyped
    simpa [pre, hpreLength, List.take_take,
      List.take_left] using htaken
  have hfixed :=
    (ofFn_take_eq_iff_prefix_agrees
      tuple anchor index.val).1 hpre
  have hlast := congrArg
    (fun entries : List (Fin d) =>
      entries[index.val]?) htyped
  have hvalue : tuple index = value := by
    simpa [List.getElem?_take,
      List.getElem?_ofFn, index.isLt,
      pre, hpreLength] using hlast
  exact ⟨hvalue, fun earlier hearier =>
    hfixed earlier (Fin.lt_def.mp hearier)⟩

/-- Every printed row has the common full arity. This includes
source rows and every row produced by an anchored extension. -/
theorem unionExpandedFrameRows_length
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionExpandedFrameSemantic d → (Fin n → Fin d) → Prop)
    (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (markers : List Unit)
    (hmarkers : markers.length = n)
    (row : List (Fin d))
    (hrow : row ∈ unionExpandedFrameRows d fallback
      operation markers states) :
    row.length = n := by
  rw [unionExpandedFrameRows, List.mem_append] at hrow
  rcases hrow with hanchor | hextension
  · obtain ⟨state, hstate, hmember⟩ :=
      List.mem_flatMap.mp hanchor
    exact (hstates state hstate).2.1 row hmember
  · obtain ⟨someRow, hsomeRow, hselected⟩ :=
      List.mem_filterMap.mp hextension
    obtain ⟨candidate, hcandidate, hquery⟩ :=
      List.mem_map.mp hsomeRow
    rcases candidate with ⟨⟨index, anchor⟩, value⟩
    have hanchor : anchor ∈ states.flatMap (·.2) :=
      candidate_anchor_mem markers
        (states.flatMap (·.2)) index anchor value
        hcandidate
    obtain ⟨state, hstate, hmember⟩ :=
      List.mem_flatMap.mp hanchor
    have hanchorLength :=
      (hstates state hstate).2.1 anchor hmember
    let typedAnchor :=
      malTsevRowTuple fallback n anchor
    have hprinted : List.ofFn typedAnchor = anchor :=
      malTsevRowTuple_ofFn fallback anchor hanchorLength
    have hrun :
        (unionAnchorExtensionProgram d fallback operation).run
          (((index, List.ofFn typedAnchor), value), states) =
            some row := by
      simpa only [hprinted] using
        (hquery.trans (by simpa using hselected))
    have hindex : index < n := by
      have hc : index < markers.length := by
        have h := hcandidate
        simp [unionAnchorCandidates,
          List.mem_flatMap] at h
        exact h.1
      omega
    let coordinate : Fin n := ⟨index, hindex⟩
    exact (unionAnchorExtensionProgram_sound
      fallback operation hmalTsev relation states
      hstates typedAnchor coordinate value row hrun).1

/-- Every expanded row belongs to one of the supplied constituent
relations. -/
theorem unionExpandedFrameRows_sound
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionExpandedFrameSemantic d → (Fin n → Fin d) → Prop)
    (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (markers : List Unit)
    (hmarkers : markers.length = n)
    (row : List (Fin d))
    (hrow : row ∈ unionExpandedFrameRows d fallback
      operation markers states) :
    ∃ state ∈ states,
      relation state (malTsevRowTuple fallback n row) := by
  rw [unionExpandedFrameRows, List.mem_append] at hrow
  rcases hrow with hanchor | hextension
  · obtain ⟨state, hstate, hmember⟩ :=
      List.mem_flatMap.mp hanchor
    have hlen := (hstates state hstate).2.1 row hmember
    have hprinted :=
      malTsevRowTuple_ofFn fallback row hlen
    exact ⟨state, hstate,
      (hstates state hstate).2.2.2.subset
        (malTsevRowTuple fallback n row)
        (by rw [hprinted]; exact hmember)⟩
  · obtain ⟨someRow, hsomeRow, hselected⟩ :=
      List.mem_filterMap.mp hextension
    obtain ⟨candidate, hcandidate, hquery⟩ :=
      List.mem_map.mp hsomeRow
    rcases candidate with ⟨⟨index, anchor⟩, value⟩
    have hanchor : anchor ∈ states.flatMap (·.2) :=
      candidate_anchor_mem markers
        (states.flatMap (·.2)) index anchor value
        hcandidate
    obtain ⟨state, hstate, hmember⟩ :=
      List.mem_flatMap.mp hanchor
    have hanchorLength :=
      (hstates state hstate).2.1 anchor hmember
    let typedAnchor :=
      malTsevRowTuple fallback n anchor
    have hprinted : List.ofFn typedAnchor = anchor :=
      malTsevRowTuple_ofFn fallback anchor hanchorLength
    have hrun :
        (unionAnchorExtensionProgram d fallback operation).run
          (((index, List.ofFn typedAnchor), value), states) =
            some row := by
      simpa only [hprinted] using
        (hquery.trans (by simpa using hselected))
    have hc : index < markers.length := by
      have h := hcandidate
      simp [unionAnchorCandidates,
        List.mem_flatMap] at h
      exact h.1
    let coordinate : Fin n := ⟨index, by omega⟩
    exact (unionAnchorExtensionProgram_sound
      fallback operation hmalTsev relation states
      hstates typedAnchor coordinate value row hrun).2.1

/-- The expanded physical rows form a genuine common-prefix frame
for the union. Its size is polynomial in the supplied frame bytes;
the source-paid program and row-count bound are separate theorems. -/
theorem unionExpandedFrameRows_isFrame
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : State_caiChenUnionExpandedFrameSemantic d → (Fin n → Fin d) → Prop)
    (states : List (State_caiChenUnionExpandedFrameSemantic d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (hunionPreserves : PreservesRelation operation
      (fun tuple => ∃ state ∈ states, relation state tuple))
    (markers : List Unit)
    (hmarkers : markers.length = n) :
    MalTsevFrame
      (fun tuple => ∃ state ∈ states, relation state tuple)
      (fun tuple => List.ofFn tuple ∈
        unionExpandedFrameRows d fallback operation
          markers states) := by
  let union : (Fin n → Fin d) → Prop :=
    fun tuple => ∃ state ∈ states, relation state tuple
  let rows := unionExpandedFrameRows d fallback
    operation markers states
  refine ⟨?_, ?_, ?_⟩
  · intro tuple hrow
    obtain ⟨state, hstate, hrelation⟩ :=
      unionExpandedFrameRows_sound fallback
        operation hmalTsev relation states hstates
        markers hmarkers (List.ofFn tuple) hrow
    have hsame : malTsevRowTuple fallback n
        (List.ofFn tuple) = tuple := by
      apply List.ofFn_injective
      simpa using malTsevRowTuple_ofFn fallback
        (List.ofFn tuple) (List.length_ofFn)
    exact ⟨state, hstate, by
      simpa [hsame] using hrelation⟩
  · intro tuple htuple
    obtain ⟨state, hstate, hrelation⟩ := htuple
    obtain ⟨anchor, hframeAnchor⟩ :=
      (hstates state hstate).2.2.2.nonempty_of_nonempty
        tuple hrelation
    refine ⟨anchor, ?_⟩
    exact anchor_mem_expanded fallback operation markers
      states (List.ofFn anchor)
        (anchor_mem_of_state states state hstate
          (List.ofFn anchor) hframeAnchor)
  · intro i first second hfirst hsecond hprefix
    obtain ⟨firstState, hfirstState,
      hfirstRelation⟩ := hfirst
    obtain ⟨secondState, hsecondState,
      hsecondRelation⟩ := hsecond
    obtain ⟨anchor, _, hanchorFrame, _,
      hanchorValue, _, _⟩ :=
      (hstates firstState hfirstState).2.2.2.commonPrefix
        i first first hfirstRelation hfirstRelation
        (by intro _ _; rfl)
    have hanchorMember :
        List.ofFn anchor ∈ states.flatMap (·.2) :=
      anchor_mem_of_state states firstState hfirstState
        (List.ofFn anchor) hanchorFrame
    have hanchorRelation : union anchor :=
      ⟨firstState, hfirstState,
        (hstates firstState hfirstState).2.2.2.subset
          anchor hanchorFrame⟩
    have hconnected : CoPrefixAt union i
        (anchor i) (second i) :=
      ⟨first, second,
        ⟨firstState, hfirstState, hfirstRelation⟩,
        ⟨secondState, hsecondState, hsecondRelation⟩,
        hanchorValue.symm, rfl, fun j hj =>
          hprefix j (Fin.lt_def.mp hj)⟩
    obtain ⟨row, hquery⟩ :=
      (unionAnchorExtensionProgram_isSome_iff
        fallback operation hmalTsev relation states
        hstates hunionPreserves anchor hanchorRelation
        i (second i)).2 hconnected
    obtain ⟨hlen, hrowRelation, hchild⟩ :=
      unionAnchorExtensionProgram_sound
        fallback operation hmalTsev relation states
        hstates anchor i (second i) row hquery
    let witness := malTsevRowTuple fallback n row
    have hwitnessRow : List.ofFn witness = row :=
      malTsevRowTuple_ofFn fallback row hlen
    have hrowMember : row ∈ rows :=
      extension_mem_expanded fallback operation markers
        states i.val (by omega) (List.ofFn anchor)
          hanchorMember (second i) row hquery
    obtain ⟨hvalue, hearlier⟩ :=
      child_row_fields fallback anchor i (second i)
        row hlen hchild
    refine ⟨anchor, witness, ?_, ?_, ?_, ?_, ?_⟩
    · exact anchor_mem_expanded fallback operation
        markers states (List.ofFn anchor) hanchorMember
    · simpa only [hwitnessRow] using hrowMember
    · exact hanchorValue
    · exact hvalue
    · intro j hj
      exact (hearlier j (Fin.lt_def.mpr hj)).symm

end SymPlGH.Problem.CaiChen
