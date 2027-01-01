module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedRowProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameRootSemantic

/-!
# Correctness of deterministically selected normalized frame rows

The physical root and first-record choices yield the same semantic
invariant as the choice-based normalization: each observed value has
a related witness with its requested coordinate and a prefix equal
to the one selected anchor row for its entire co-prefix class.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevFrameNormalizedRowSemantic.Records (d n : ℕ)
    (frames : List (Fin n → Fin d)) :=
  malTsevFrameCoPrefixRecords n (frames.map List.ofFn)
open MalTsevFrameNormalizedRowSemantic

/-- The deterministically selected first anchor row. Its definition
uses the exact same physical choices as the source-paid printer. -/
def malTsevFrameAnchorRow {d : ℕ}
    (default : Fin d)
    (records : List
      (ℕ × (List (Fin d) × List (Fin d))))
    (query : ℕ × Fin d) : List (Fin d) :=
  let root :=
    (firstMalTsevCoPrefixRoot (query, records)).getD default
  ((firstMalTsevCoPrefixRecord
    (query.1, (root, root)) records).getD (0, ([], []))).2.1

/-- Every observed value prints a full related row. All earlier
entries equal one physically selected anchor, which depends only on
its co-prefix class. -/
theorem malTsevFrameNormalizedRow_observed
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d)
    (hvalue : ObservedAt relation index value) :
    ∃ anchor witness : Fin n → Fin d,
      malTsevFrameAnchorRow default
        (Records d n frames) (index.val, value) =
          List.ofFn anchor ∧
      malTsevFrameNormalizedRow default operation
        (Records d n frames) (index.val, value) =
          List.ofFn witness ∧
      relation witness ∧ witness index = value ∧
      ∀ earlier : Fin n, earlier < index →
        witness earlier = anchor earlier := by
  let records := Records d n frames
  obtain ⟨root, hroot⟩ :=
    firstFrameRoot_exists_of_observed relation frames hframe
      index value hvalue
  have hconnected : CoPrefixAt relation index root value :=
    firstFrameRoot_connected relation frames hframe
      index value root hroot
  obtain ⟨firstTuple, hfirstRelation, hfirstValue⟩ :
      ObservedAt relation index root := by
    obtain ⟨firstTuple, _, hfirstRelation, _,
      hfirstValue, _, _⟩ := hconnected
    exact ⟨firstTuple, hfirstRelation, hfirstValue⟩
  have hselfRoot : CoPrefixAt relation index root root :=
    coPrefixAt_refl firstTuple hfirstRelation hfirstValue
  obtain ⟨anchorRecord, hanchorRecord⟩ :=
    firstFrameRecord_exists_of_connected relation frames hframe
      index root root hselfRoot
  obtain ⟨anchor, anchorSecond, hanchorEq,
      hanchorFrame, _, hanchorValue, _, _⟩ :=
    firstFrameRecord_spec relation frames hframe index root root
      anchorRecord hanchorRecord
  obtain ⟨pairRecord, hpairRecord⟩ :=
    firstFrameRecord_exists_of_connected relation frames hframe
      index root value hconnected
  obtain ⟨pairFirst, pairSecond, hpairEq,
      hpairFirstFrame, hpairSecondFrame,
      hpairFirstValue, hpairSecondValue, hpairPrefix⟩ :=
    firstFrameRecord_spec relation frames hframe index root value
      pairRecord hpairRecord
  have hselfValue : malTsevCoPrefixRecordExists
      (index.val, (value, value)) records = true :=
    (frameRecordExists_iff_coPrefixAt relation frames hframe
      index value value).mpr (by
        obtain ⟨tuple, htuple, htupleValue⟩ := hvalue
        exact coPrefixAt_refl tuple htuple htupleValue)
  let witness : Fin n → Fin d := fun slot =>
    operation (anchor slot) (pairFirst slot) (pairSecond slot)
  refine ⟨anchor, witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [malTsevFrameAnchorRow, records, hroot,
      hanchorRecord, hanchorEq]
  · have hpointwise := malTsevPointwiseProgram_eq_ofFn
      d n default operation
        (List.ofFn anchor) (List.ofFn pairFirst)
        (List.ofFn pairSecond) (by simp) (by simp) (by simp)
    simpa [malTsevFrameNormalizedRow, records, hroot,
      hanchorRecord, hpairRecord, hanchorEq, hpairEq,
      hselfValue, malTsevPointwiseProgram_run,
      witness, SymPlGH.Encoding.Table.entry_ofFn]
      using hpointwise
  · exact hpreserves anchor pairFirst pairSecond
      (hframe.subset anchor hanchorFrame)
      (hframe.subset pairFirst hpairFirstFrame)
      (hframe.subset pairSecond hpairSecondFrame)
  · change operation (anchor index) (pairFirst index)
      (pairSecond index) = value
    rw [hanchorValue, hpairFirstValue, hpairSecondValue]
    exact hmalTsev.1 root value
  · intro earlier hearier
    change operation (anchor earlier) (pairFirst earlier)
      (pairSecond earlier) = anchor earlier
    rw [hpairPrefix earlier hearier]
    exact hmalTsev.2 (anchor earlier) (pairSecond earlier)

/-- An unobserved value has no self-pair in a genuine frame, so the
source-paid row printer emits the short absence row. -/
theorem malTsevFrameNormalizedRow_absent
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d)
    (hmissing : ¬ ObservedAt relation index value) :
    malTsevFrameNormalizedRow default operation
      (Records d n frames) (index.val, value) = [] := by
  have hnotConnected :
      ¬ CoPrefixAt relation index value value := by
    intro hconnected
    obtain ⟨first, _, hfirst, _, hvalue, _, _⟩ := hconnected
    exact hmissing ⟨first, hfirst, hvalue⟩
  have hfalse : malTsevCoPrefixRecordExists
      (index.val, (value, value))
      (Records d n frames) = false := by
    cases h : malTsevCoPrefixRecordExists
        (index.val, (value, value))
        (Records d n frames) with
    | false => rfl
    | true =>
        exact False.elim (hnotConnected
          ((frameRecordExists_iff_coPrefixAt relation frames
            hframe index value value).mp h))
  simp [malTsevFrameNormalizedRow, hfalse]

/-- Physical anchor selection is coherent across connected values.
The equality is literal equality of printed rows, not only equality
of visible classes. -/
theorem malTsevFrameAnchorRow_eq_of_connected
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d)
    (hconnected : CoPrefixAt relation index left right) :
    malTsevFrameAnchorRow default
      (Records d n frames) (index.val, left) =
    malTsevFrameAnchorRow default
      (Records d n frames) (index.val, right) := by
  have hroot := firstFrameRoot_eq_of_connected operation
    hmalTsev relation hpreserves frames hframe index
      left right hconnected
  simp [malTsevFrameAnchorRow, hroot]

end SymPlGH.Complexity.Structured
