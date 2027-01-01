module

public import SymPlGH.Complexity.Structured.MalTsevFrameRootProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixSemantic
public import SymPlGH.Core.MalTsevFrameNormalize
public import Mathlib.Tactic
/-!
# Printed roots and semantic co-prefix classes

On canonical rows of a supplied finite Mal'tsev frame, the physical
record-existence test agrees exactly with semantic co-prefix
connectivity. This is the bridge needed to interpret the least
physical root as a coherent class choice.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- A physical record scan decides precisely the co-prefix relation
when its input is the canonical printing of a supplied frame. -/
theorem frameRecordExists_iff_coPrefixAt
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d) :
    malTsevCoPrefixRecordExists
      (index.val, (left, right))
      (malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
        true ↔
      CoPrefixAt relation index left right := by
  rw [malTsevCoPrefixRecordExists_eq_true_iff]
  constructor
  · rintro ⟨record, hrecord, hmatches⟩
    rcases record with ⟨position, first, second⟩
    have hfields : (index.val = position ∧
        first[index.val]? = some left) ∧
        second[index.val]? = some right := by
      simpa [malTsevCoPrefixRecordMatches] using hmatches
    obtain ⟨⟨hposition, hleft⟩, hright⟩ := hfields
    subst position
    obtain ⟨_, hfirst, hsecond, hprefix⟩ :=
      mem_malTsevFrameCoPrefixRecords_iff.mp hrecord
    obtain ⟨firstTuple, hfirstFrame, rfl⟩ :=
      List.mem_map.mp hfirst
    obtain ⟨secondTuple, hsecondFrame, rfl⟩ :=
      List.mem_map.mp hsecond
    have hleftValue : firstTuple index = left := by
      simpa using hleft
    have hrightValue : secondTuple index = right := by
      simpa using hright
    exact ⟨firstTuple, secondTuple,
      hframe.subset firstTuple hfirstFrame,
      hframe.subset secondTuple hsecondFrame,
      hleftValue, hrightValue,
      (ofFn_take_eq_iff_commonPrefix firstTuple
        secondTuple index).mp hprefix⟩
  · rintro ⟨first, second, hfirst, hsecond,
      hleft, hright, hprefix⟩
    obtain ⟨witnessFirst, witnessSecond, hrecord,
      hwleft, hwright⟩ :=
      exists_coPrefixRecord_of_malTsevFrame relation frames
        hframe index first second hfirst hsecond hprefix
    refine ⟨(index.val,
      (List.ofFn witnessFirst, List.ofFn witnessSecond)),
      hrecord, ?_⟩
    simp [malTsevCoPrefixRecordMatches,
      hwleft.trans hleft, hwright.trans hright]

/-- A selected physical root belongs to the semantic co-prefix
class of the requested observed value. -/
theorem firstFrameRoot_connected
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (value root : Fin d)
    (hroot : firstMalTsevCoPrefixRoot
      ((index.val, value),
        malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
          some root) :
    CoPrefixAt relation index root value := by
  exact (frameRecordExists_iff_coPrefixAt relation frames
    hframe index root value).mp
      (firstMalTsevCoPrefixRoot_sound _ root hroot)

/-- An actually observed coordinate value has a defined physical
root. The self-pair record at that value witnesses nonemptiness of
the filtered fixed-domain root list. -/
theorem firstFrameRoot_exists_of_observed
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d)
    (hvalue : ObservedAt relation index value) :
    ∃ root : Fin d,
      firstMalTsevCoPrefixRoot
        ((index.val, value),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
            some root := by
  obtain ⟨tuple, htuple, htupleValue⟩ := hvalue
  have hself : CoPrefixAt relation index value value :=
    coPrefixAt_refl tuple htuple htupleValue
  have hmatch : malTsevCoPrefixRootMatches
      ((index.val, value),
        malTsevFrameCoPrefixRecords n (frames.map List.ofFn))
      value = true :=
    (frameRecordExists_iff_coPrefixAt relation frames hframe
      index value value).mpr hself
  have hmem : value ∈
      (List.finRange d).filter
        (malTsevCoPrefixRootMatches
          ((index.val, value),
            malTsevFrameCoPrefixRecords n (frames.map List.ofFn))) :=
    List.mem_filter.mpr ⟨by simp, hmatch⟩
  have hne : (List.finRange d).filter
      (malTsevCoPrefixRootMatches
        ((index.val, value),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn))) ≠ [] :=
    List.ne_nil_of_mem hmem
  let selected := firstMalTsevCoPrefixRoot
      ((index.val, value),
        malTsevFrameCoPrefixRecords n (frames.map List.ofFn))
  have hselected : selected ≠ none := by
    simpa [selected, firstMalTsevCoPrefixRoot,
      List.head?_eq_none_iff] using hne
  cases h : selected with
  | none => exact False.elim (hselected h)
  | some root => exact ⟨root, h⟩

/-- Connected values use exactly the same physical root. This is
the coherence point of the normalization, and uses both Mal'tsev
identities and relation preservation through co-prefix transitivity. -/
theorem firstFrameRoot_eq_of_connected
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d)
    (hconnected : CoPrefixAt relation index left right) :
    firstMalTsevCoPrefixRoot
      ((index.val, left),
        malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
    firstMalTsevCoPrefixRoot
      ((index.val, right),
        malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) := by
  have hpred :
      malTsevCoPrefixRootMatches
        ((index.val, left),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
      malTsevCoPrefixRootMatches
        ((index.val, right),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) := by
    funext root
    have hiff :
        CoPrefixAt relation index root left ↔
          CoPrefixAt relation index root right := by
      constructor
      · intro hroot
        exact coPrefixAt_trans operation hmalTsev relation
          hpreserves hroot hconnected
      · intro hroot
        exact coPrefixAt_trans operation hmalTsev relation
          hpreserves hroot (coPrefixAt_symm hconnected)
    have hleft := frameRecordExists_iff_coPrefixAt
      relation frames hframe index root left
    have hright := frameRecordExists_iff_coPrefixAt
      relation frames hframe index root right
    cases hl : malTsevCoPrefixRootMatches
        ((index.val, left),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn))
        root <;>
      cases hr : malTsevCoPrefixRootMatches
        ((index.val, right),
          malTsevFrameCoPrefixRecords n (frames.map List.ofFn))
        root <;>
      simp_all [malTsevCoPrefixRootMatches]
  simp [firstMalTsevCoPrefixRoot, hpred]

/-- The first selected physical record decodes to two actual frame
tuples with the requested values and common earlier prefix. -/
theorem firstFrameRecord_spec
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d)
    (record : ℕ × (List (Fin d) × List (Fin d)))
    (hselected : firstMalTsevCoPrefixRecord
      (index.val, (left, right))
      (malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
        some record) :
    ∃ first second : Fin n → Fin d,
      record = (index.val,
        (List.ofFn first, List.ofFn second)) ∧
      first ∈ frames ∧ second ∈ frames ∧
      first index = left ∧ second index = right ∧
      ∀ earlier : Fin n, earlier < index →
        first earlier = second earlier := by
  obtain ⟨hrecord, hmatches⟩ :=
    firstMalTsevCoPrefixRecord_sound
      (index.val, (left, right)) _ record hselected
  rcases record with ⟨position, firstRow, secondRow⟩
  have hfields : (index.val = position ∧
      firstRow[index.val]? = some left) ∧
      secondRow[index.val]? = some right := by
    simpa [malTsevCoPrefixRecordMatches] using hmatches
  obtain ⟨⟨hposition, hleft⟩, hright⟩ := hfields
  subst position
  obtain ⟨_, hfirst, hsecond, hprefix⟩ :=
    mem_malTsevFrameCoPrefixRecords_iff.mp hrecord
  obtain ⟨firstTuple, hfirstFrame, rfl⟩ :=
    List.mem_map.mp hfirst
  obtain ⟨secondTuple, hsecondFrame, rfl⟩ :=
    List.mem_map.mp hsecond
  refine ⟨firstTuple, secondTuple, rfl,
    hfirstFrame, hsecondFrame, ?_, ?_, ?_⟩
  · simpa using hleft
  · simpa using hright
  · exact (ofFn_take_eq_iff_commonPrefix firstTuple
      secondTuple index).mp hprefix

/-- Every semantic co-prefix pair has a selected first physical
record; the machine need not invent missing frame rows. -/
theorem firstFrameRecord_exists_of_connected
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d)
    (hconnected : CoPrefixAt relation index left right) :
    ∃ record : ℕ × (List (Fin d) × List (Fin d)),
      firstMalTsevCoPrefixRecord
        (index.val, (left, right))
        (malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
          some record := by
  have hexists : malTsevCoPrefixRecordExists
      (index.val, (left, right))
      (malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) =
        true :=
    (frameRecordExists_iff_coPrefixAt relation frames hframe
      index left right).mpr hconnected
  have hsome : (firstMalTsevCoPrefixRecord
      (index.val, (left, right))
      (malTsevFrameCoPrefixRecords n (frames.map List.ofFn))).isSome =
        true :=
    (firstMalTsevCoPrefixRecord_isSome_iff _ _).mpr
      ((malTsevCoPrefixRecordExists_eq_true_iff _ _).mp
        hexists)
  cases h : firstMalTsevCoPrefixRecord
      (index.val, (left, right))
      (malTsevFrameCoPrefixRecords n (frames.map List.ofFn)) with
  | none => simp [h] at hsome
  | some record => exact ⟨record, rfl⟩

end SymPlGH.Complexity.Structured
