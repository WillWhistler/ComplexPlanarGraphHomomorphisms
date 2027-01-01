module

public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram
public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Co-prefix records supplied by a semantic Mal'tsev frame

The source-paid co-prefix writer sees only a supplied physical frame.
The semantic frame property ensures that every relation pair sharing
a prefix has a corresponding *printed* pair of frame rows. This does
not strengthen the pairwise property into a normalized witness table.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The physical prefix test on canonical rows is exactly the typed
common-prefix proposition. -/
theorem ofFn_take_eq_iff_commonPrefix
    {d n : ℕ} (first second : Fin n → Fin d) (index : Fin n) :
    (List.ofFn first).take index.val =
        (List.ofFn second).take index.val ↔
      ∀ earlier : Fin n, earlier < index →
        first earlier = second earlier := by
  simpa [equalFramedPrefixes_true_iff] using
    (equalFramedPrefixes_fin_iff (finBitEncoding d) n
      (List.ofFn first) (List.ofFn second)
      (by simp) (by simp) index)

/-- Every pair of related tuples sharing a typed prefix is represented
by an actual output pair of the supplied frame-row list. The frame
and relation are hypotheses, not constructed here. -/
theorem exists_coPrefixRecord_of_malTsevFrame
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : SymPlGH.Core.MalTsevFrame
      relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (first second : Fin n → Fin d)
    (hfirst : relation first) (hsecond : relation second)
    (hprefix : ∀ earlier : Fin n, earlier < index →
      first earlier = second earlier) :
    ∃ witnessFirst witnessSecond : Fin n → Fin d,
      (index.val,
        (List.ofFn witnessFirst, List.ofFn witnessSecond)) ∈
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn) ∧
      witnessFirst index = first index ∧
      witnessSecond index = second index := by
  obtain ⟨witnessFirst, witnessSecond, hwfirst, hwsecond,
    hvalueFirst, hvalueSecond, hshared⟩ :=
      hframe.commonPrefix index first second hfirst hsecond
        (fun earlier hearier => hprefix earlier (Fin.lt_def.mpr hearier))
  refine ⟨witnessFirst, witnessSecond, ?_, hvalueFirst, hvalueSecond⟩
  rw [mem_malTsevFrameCoPrefixRecords_iff]
  refine ⟨index.isLt, List.mem_map.mpr ⟨witnessFirst, hwfirst, rfl⟩,
    List.mem_map.mpr ⟨witnessSecond, hwsecond, rfl⟩, ?_⟩
  exact (ofFn_take_eq_iff_commonPrefix witnessFirst
    witnessSecond index).2
      (fun earlier hearier => hshared earlier (Fin.lt_def.mp hearier))

end SymPlGH.Complexity.Structured
