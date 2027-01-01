module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinRoundProgram
public import SymPlGH.Complexity.Structured.MalTsevIndexedPinAvailableSemantic
public import SymPlGH.Complexity.Structured.MalTsevOneRoundPinSemantic

/-!
# Correctness of the source-paid indexed pin

For a relation whose earlier coordinates are already fixed, the
physical two-coordinate availability program and one-round
printer output a common-prefix frame after pinning the next
coordinate. The pin index is physically supplied; correctness
requires a valid Fin n index and explicit Mal'tsev hypotheses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

private theorem indexedCandidate_mem_physical
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (pinIndex : Fin n) (value : Fin d)
    (frames : List (Fin n → Fin d))
    (available : List (List (Fin d)))
    (havailable : ∀ row ∈ available,
      row.length = n)
    (tuple : Fin n → Fin d)
    (hcandidate : IndexedPinRoundFrame operation
      (fun source => source ∈ frames)
      (fun source => List.ofFn source ∈ available)
        pinIndex value tuple) :
    List.ofFn tuple ∈ malTsevIndexedPinRoundRows
      default operation pinIndex.val value markers
        (frames.map List.ofFn) available := by
  let seed := frames.map List.ofFn ++ available
  have hseedLength : ∀ row ∈ seed,
      row.length = markers.length := by
    intro row hrow
    obtain hframe | havailableRow :=
      List.mem_append.mp hrow
    · obtain ⟨source, _, rfl⟩ :=
        List.mem_map.mp hframe
      simp [hlen]
    · exact (havailable row havailableRow).trans
        hlen.symm
  have hseedOf : ∀ source : Fin n → Fin d,
      PinRoundSeed
        (fun tuple => tuple ∈ frames)
        (fun tuple => List.ofFn tuple ∈ available)
          source →
      List.ofFn source ∈ seed := by
    intro source hsource
    rcases hsource with hframe | havailableRow
    · exact List.mem_append.mpr
        (Or.inl (List.mem_map.mpr
          ⟨source, hframe, rfl⟩))
    · exact List.mem_append.mpr
        (Or.inr havailableRow)
  have hround : List.ofFn tuple ∈
      malTsevProjectedWitnessRound default operation
        (malTsevMarkerIndices markers) seed := by
    rw [mem_malTsevProjectedWitnessRound_full_iff
      default operation markers seed hseedLength]
    rcases hcandidate.1 with hsource |
      ⟨first, second, third, hfirst, hsecond,
        hthird, rfl⟩
    · exact Or.inl (hseedOf tuple hsource)
    · right
      refine ⟨List.ofFn first, hseedOf first hfirst,
        List.ofFn second, hseedOf second hsecond,
        List.ofFn third, hseedOf third hthird, ?_⟩
      calc
        List.ofFn (tupleTernaryOperation
          operation first second third) =
            List.ofFn (fun i : Fin n =>
              operation (first i) (second i)
                (third i)) := rfl
        _ = _ := by
          simpa [SymPlGH.Encoding.Table.entry] using
            (malTsevPointwiseProgram_eq_ofFn d n
              default operation (List.ofFn first)
              (List.ofFn second) (List.ofFn third)
              (by simp) (by simp) (by simp)).symm
  apply List.mem_filter.mpr
  refine ⟨hround, ?_⟩
  simp [malTsevProjectedKey, pinIndex.isLt,
    hcandidate.2]

private theorem indexedRoundRows_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit)
    (pinIndex : Fin n) (value : Fin d)
    (frames : List (Fin n → Fin d))
    (hframe : ∀ tuple ∈ frames, relation tuple)
    (available : List (List (Fin d)))
    (havailable : ∀ row ∈ available,
      ∃ tuple : Fin n → Fin d,
        row = List.ofFn tuple ∧ relation tuple)
    (tuple : Fin n → Fin d)
    (hrow : List.ofFn tuple ∈
      malTsevIndexedPinRoundRows default
        operation pinIndex.val value markers
          (frames.map List.ofFn) available) :
    relation tuple ∧ tuple pinIndex = value := by
  have hround : List.ofFn tuple ∈
      malTsevProjectedWitnessRound default operation
        (malTsevMarkerIndices markers)
        (frames.map List.ofFn ++ available) :=
    malTsevFilterProjectedWitnesses_subset default
      [pinIndex.val] [[value]] _ _ hrow
  have hseed : ∀ row ∈
      frames.map List.ofFn ++ available,
      ∃ source : Fin n → Fin d,
        row = List.ofFn source ∧ relation source := by
    intro row hseedRow
    rcases List.mem_append.mp hseedRow with
      hframes | havailableRow
    · obtain ⟨source, hsource, rfl⟩ :=
        List.mem_map.mp hframes
      exact ⟨source, rfl,
        hframe source hsource⟩
    · exact havailable row havailableRow
  obtain ⟨source, hsame, hrelation⟩ :=
    malTsevProjectedWitnessRound_sound default
      operation relation hpreserves
      (malTsevMarkerIndices markers)
      (frames.map List.ofFn ++ available)
        hseed (List.ofFn tuple) hround
  have htuple : tuple = source :=
    List.ofFn_injective hsame
  have hpin : tuple pinIndex = value := by
    have haccept : decide
        (malTsevProjectedKey default
          [pinIndex.val]
          (List.ofFn tuple) ∈ [[value]]) = true :=
      (List.mem_filter.mp hrow).2
    have hmember := of_decide_eq_true haccept
    simpa [malTsevProjectedKey,
      pinIndex.isLt] using hmember
  exact ⟨htuple ▸ hrelation, hpin⟩

/-- The physical indexed-pin row list is a common-prefix frame.
The relation must already be constant at coordinates before k;
that invariant is established by a prefix-pinning fold. -/
theorem malTsevIndexedPinPhysicalRows_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (markers : List Unit) (hlen : markers.length = n)
    (pinIndex : Fin n) (value : Fin d)
    (hconstant : ∀ first second,
      relation first → relation second →
      ∀ j : Fin n, j.val < pinIndex.val →
        first j = second j) :
    let available :=
      malTsevIndexedPinAvailableRows default
        operation pinIndex.val value
        (frames.map List.ofFn) markers
    MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (fun tuple =>
        List.ofFn tuple ∈
          malTsevIndexedPinRoundRows default
            operation pinIndex.val value markers
              (frames.map List.ofFn) available) := by
  dsimp
  let available :=
    malTsevIndexedPinAvailableRows default
      operation pinIndex.val value
        (frames.map List.ofFn) markers
  have havailableSound : ∀ row ∈ available,
      ∃ source : Fin n → Fin d,
        row = List.ofFn source ∧ relation source := by
    intro row hrow
    obtain ⟨source, hsame, hrelation, _⟩ :=
      malTsevIndexedPinAvailableRows_sound
        default operation relation hpreserves
          frames hframe.subset markers
          pinIndex value row hrow
    exact ⟨source, hsame, hrelation⟩
  have havailableLength : ∀ row ∈ available,
      row.length = n := by
    intro row hrow
    obtain ⟨source, rfl, _⟩ :=
      havailableSound row hrow
    simp
  have hsemantic : MalTsevFrame
      (fun tuple => relation tuple ∧
        tuple pinIndex = value)
      (IndexedPinRoundFrame operation
        (fun tuple => tuple ∈ frames)
        (fun tuple => List.ofFn tuple ∈ available)
        pinIndex value) := by
    apply indexedPinRoundFrame_isFrame
      operation hmalTsev relation
      (fun tuple => tuple ∈ frames)
      (fun tuple => List.ofFn tuple ∈ available)
      hpreserves hframe
    · intro tuple htuple
      obtain ⟨source, hsame, hrelation, _⟩ :=
        malTsevIndexedPinAvailableRows_sound
          default operation relation hpreserves
            frames hframe.subset markers pinIndex
              value (List.ofFn tuple) htuple
      have htupleEq : tuple = source :=
        List.ofFn_injective hsame
      exact htupleEq ▸ hrelation
    · exact hconstant
    · intro index tuple htuple hpin
      exact malTsevIndexedPinAvailableRows_covers
        default operation hmalTsev relation
          hpreserves frames hframe markers hlen
            pinIndex value index tuple htuple hpin
  have hcontains : ∀ tuple : Fin n → Fin d,
      IndexedPinRoundFrame operation
        (fun source => source ∈ frames)
        (fun source => List.ofFn source ∈ available)
          pinIndex value tuple →
      List.ofFn tuple ∈
        malTsevIndexedPinRoundRows default
          operation pinIndex.val value markers
            (frames.map List.ofFn) available := by
    intro tuple htuple
    exact indexedCandidate_mem_physical
      default operation markers hlen pinIndex
        value frames available havailableLength
          tuple htuple
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    exact indexedRoundRows_sound default operation
      relation hpreserves markers pinIndex
        value frames hframe.subset available
          havailableSound tuple htuple
  · intro tuple htuple
    obtain ⟨source, hsource⟩ :=
      hsemantic.nonempty_of_nonempty tuple htuple
    exact ⟨source, hcontains source hsource⟩
  · intro index first second hfirst hsecond hprefix
    obtain ⟨witnessFirst, witnessSecond,
      hwitnessFirst, hwitnessSecond, hfirstValue,
      hsecondValue, hshared⟩ :=
      hsemantic.commonPrefix index first second
        hfirst hsecond hprefix
    exact ⟨witnessFirst, witnessSecond,
      hcontains witnessFirst hwitnessFirst,
      hcontains witnessSecond hwitnessSecond,
      hfirstValue, hsecondValue, hshared⟩

end SymPlGH.Complexity.Structured
