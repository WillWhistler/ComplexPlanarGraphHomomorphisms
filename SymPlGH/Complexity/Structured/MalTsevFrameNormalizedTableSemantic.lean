module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableProgram
public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedRowSemantic
public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalQuery
public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalFoldCorrect

/-!
# A source-paid normalized frame table is a coherent witness table

The semantic query below decodes the exact row printed by the
deterministic frame normalizer. Under an explicitly supplied finite
frame and fixed Mal'tsev preservation data, those decoded rows have
the witness-table soundness, completeness, and common-prefix laws.
The supplied frame's first member is the separate base witness.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevFrameNormalizedTableSemantic.Records (d n : ℕ)
    (frames : List (Fin n → Fin d)) :=
  malTsevFrameCoPrefixRecords n (frames.map List.ofFn)
open MalTsevFrameNormalizedTableSemantic

private theorem entry_ofFn_function {d n : ℕ}
    (tuple : Fin n → Fin d)
    (hlen : (List.ofFn tuple).length = n) :
    SymPlGH.Encoding.Table.entry (List.ofFn tuple) hlen =
      tuple := by
  funext slot
  exact SymPlGH.Encoding.Table.entry_ofFn tuple hlen slot

/-- Decode the exact deterministic short row at a typed key. A key
supplies a domain element, so the positive-domain branch is the only
one reached by actual queries. -/
noncomputable def malTsevFrameNormalizedQuery
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (index : Fin n) (value : Fin d) :
    Option (Fin n → Fin d) :=
  if hd : 0 < d then
    let row := malTsevFrameNormalizedRow ⟨0, hd⟩ operation
      (Records d n frames) (index.val, value)
    if hrow : row.length = n then
      some (SymPlGH.Encoding.Table.entry row hrow)
    else none
  else none

/-- Defined printed queries are genuine related tuples with the
requested coordinate value. -/
theorem malTsevFrameNormalizedQuery_sound
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (value : Fin d)
    (tuple : Fin n → Fin d)
    (hquery : malTsevFrameNormalizedQuery operation frames
      index value = some tuple) :
    relation tuple ∧ tuple index = value := by
  have hd : 0 < d := Nat.zero_lt_of_lt value.isLt
  by_cases hobserved : ObservedAt relation index value
  · obtain ⟨anchor, witness, _, hrow, hrelation, hvalue, _⟩ :=
      malTsevFrameNormalizedRow_observed ⟨0, hd⟩ operation
        hmalTsev relation hpreserves frames hframe
        index value hobserved
    have hsame : witness = tuple := by
      unfold malTsevFrameNormalizedQuery at hquery
      simp only [dite_eq_left hd] at hquery
      rw [hrow] at hquery
      simpa [entry_ofFn_function] using hquery
    subst tuple
    exact ⟨hrelation, hvalue⟩
  · have hrow := malTsevFrameNormalizedRow_absent
      ⟨0, hd⟩ operation relation frames hframe
        index value hobserved
    have hn : n ≠ 0 := by have := index.isLt; omega
    unfold malTsevFrameNormalizedQuery at hquery
    simp only [dite_eq_left hd] at hquery
    rw [hrow] at hquery
    split_ifs at hquery with hlen
    · exact False.elim (hn hlen.symm)

/-- Every related tuple has a defined normalized query at each of
its coordinate values. -/
theorem malTsevFrameNormalizedQuery_complete
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (tuple : Fin n → Fin d)
    (htuple : relation tuple) :
    ∃ witness : Fin n → Fin d,
      malTsevFrameNormalizedQuery operation frames
        index (tuple index) = some witness := by
  have hd : 0 < d := Nat.zero_lt_of_lt (tuple index).isLt
  obtain ⟨anchor, witness, _, hrow, _, _, _⟩ :=
    malTsevFrameNormalizedRow_observed ⟨0, hd⟩ operation
      hmalTsev relation hpreserves frames hframe
        index (tuple index) ⟨tuple, htuple, rfl⟩
  refine ⟨witness, ?_⟩
  unfold malTsevFrameNormalizedQuery
  simp only [dite_eq_left hd]
  rw [hrow]
  simp [entry_ofFn_function]

/-- Queries for co-prefix-connected values agree before the
requested coordinate because their deterministic anchors coincide. -/
theorem malTsevFrameNormalizedQuery_commonPrefix
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (index : Fin n) (left right : Fin d)
    (witnessLeft witnessRight : Fin n → Fin d)
    (hqueryLeft : malTsevFrameNormalizedQuery operation frames
      index left = some witnessLeft)
    (hqueryRight : malTsevFrameNormalizedQuery operation frames
      index right = some witnessRight)
    (hconnected : CoPrefixAt relation index left right)
    (earlier : Fin n) (hearlier : earlier < index) :
    witnessLeft earlier = witnessRight earlier := by
  have hd : 0 < d := Nat.zero_lt_of_lt left.isLt
  have hleftObserved : ObservedAt relation index left := by
    obtain ⟨tuple, _, htuple, _, hvalue, _, _⟩ := hconnected
    exact ⟨tuple, htuple, hvalue⟩
  have hrightObserved : ObservedAt relation index right := by
    obtain ⟨_, tuple, _, htuple, _, hvalue, _⟩ := hconnected
    exact ⟨tuple, htuple, hvalue⟩
  obtain ⟨anchorLeft, printedLeft,
      hanchorLeft, hrowLeft, _, _, hprefixLeft⟩ :=
    malTsevFrameNormalizedRow_observed ⟨0, hd⟩ operation
      hmalTsev relation hpreserves frames hframe
        index left hleftObserved
  obtain ⟨anchorRight, printedRight,
      hanchorRight, hrowRight, _, _, hprefixRight⟩ :=
    malTsevFrameNormalizedRow_observed ⟨0, hd⟩ operation
      hmalTsev relation hpreserves frames hframe
        index right hrightObserved
  have hleftEq : printedLeft = witnessLeft := by
    unfold malTsevFrameNormalizedQuery at hqueryLeft
    simp only [dite_eq_left hd] at hqueryLeft
    rw [hrowLeft] at hqueryLeft
    simpa [entry_ofFn_function] using hqueryLeft
  have hrightEq : printedRight = witnessRight := by
    unfold malTsevFrameNormalizedQuery at hqueryRight
    simp only [dite_eq_left hd] at hqueryRight
    rw [hrowRight] at hqueryRight
    simpa [entry_ofFn_function] using hqueryRight
  have hanchorEq : anchorLeft = anchorRight := by
    apply List.ofFn_injective
    calc
      List.ofFn anchorLeft =
        malTsevFrameAnchorRow ⟨0, hd⟩
          (Records d n frames) (index.val, left) :=
            hanchorLeft.symm
      _ = malTsevFrameAnchorRow ⟨0, hd⟩
          (Records d n frames) (index.val, right) :=
        malTsevFrameAnchorRow_eq_of_connected ⟨0, hd⟩
          operation hmalTsev relation hpreserves
            frames hframe index left right hconnected
      _ = List.ofFn anchorRight := hanchorRight
  calc
    witnessLeft earlier = printedLeft earlier :=
      congrArg (· earlier) hleftEq.symm
    _ = anchorLeft earlier := hprefixLeft earlier hearlier
    _ = anchorRight earlier := congrArg (· earlier) hanchorEq
    _ = printedRight earlier :=
      (hprefixRight earlier hearlier).symm
    _ = witnessRight earlier := congrArg (· earlier) hrightEq

/-- A supplied finite frame and preserving Mal'tsev operation
normalize to a fully coherent deterministic witness table. -/
noncomputable def MalTsevFrame.toPrintedWitnessTable
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames)) :
    MalTsevWitnessTable relation where
  query := malTsevFrameNormalizedQuery operation frames
  sound := malTsevFrameNormalizedQuery_sound operation hmalTsev
    relation hpreserves frames hframe
  complete := malTsevFrameNormalizedQuery_complete operation
    hmalTsev relation hpreserves frames hframe
  commonPrefix := by
    intro index left right witnessLeft witnessRight
      hqueryLeft hqueryRight hconnected earlier hearier
    exact malTsevFrameNormalizedQuery_commonPrefix operation
      hmalTsev relation hpreserves frames hframe
        index left right witnessLeft witnessRight
        hqueryLeft hqueryRight hconnected earlier
          (Fin.lt_def.mpr hearier)
  base := frames.head?
  base_sound := by
    intro tuple hbase
    have hmember : tuple ∈ frames :=
      List.mem_of_mem_head? (by
        simpa [Option.mem_def] using hbase)
    exact hframe.subset tuple hmember
  base_complete := by
    intro tuple htuple
    obtain ⟨witness, hmember⟩ :=
      hframe.nonempty_of_nonempty tuple htuple
    have hne : frames ≠ [] := List.ne_nil_of_mem hmember
    cases h : frames.head? with
    | none =>
        exact False.elim (hne
          (List.head?_eq_none_iff.mp h))
    | some witness => exact ⟨witness, rfl⟩

/-- The official physical-query decoder reads exactly the semantic
query of the deterministic normalized table. This identifies the
source-paid printer's output with the proved witness-table object. -/
theorem physicalMalTsevWitnessQuery_normalizedFrameTable
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (index : Fin n) (value : Fin d) :
    let printed := malTsevFrameNormalizedShortTable d operation
      (List.replicate n ()) (frames.map List.ofFn)
    physicalMalTsevWitnessQuery n printed.1.1 printed.1.2
      index.val value =
        malTsevFrameNormalizedQuery operation frames
          index value := by
  let keys := allMalTsevWitnessKeys n d
  let records := Records d n frames
  let rowFor := fun key : ℕ × Fin d =>
    if h : 0 < d then
      malTsevFrameNormalizedRow ⟨0, h⟩ operation records key
    else []
  have hmem : (index.val, value) ∈ keys := by
    simp [keys, allMalTsevWitnessKeys, List.mem_flatMap]
  have hrow :
      (keys.map rowFor)[keys.idxOf (index.val, value)]? =
        some (rowFor (index.val, value)) := by
    rw [List.getElem?_map, List.getElem?_idxOf hmem]
    rfl
  simp only [malTsevFrameNormalizedShortTable,
    List.length_replicate]
  change physicalMalTsevWitnessQuery n keys
      (keys.map rowFor) index.val value =
        malTsevFrameNormalizedQuery operation frames
          index value
  simp only [physicalMalTsevWitnessQuery, ite_eq_left hmem,
    hrow]
  have hd : 0 < d := Nat.zero_lt_of_lt value.isLt
  have hrowFor : rowFor (index.val, value) =
      malTsevFrameNormalizedRow ⟨0, hd⟩ operation
        records (index.val, value) := by
    simp [rowFor, hd]
  rw [hrowFor]
  simp [malTsevFrameNormalizedQuery, hd, records]

/-- In particular, the source-paid standard-TM2 printer provides
the exact physical witness queries certified above. -/
theorem malTsevFrameNormalizedShortTableProgram_query
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d))
    (index : Fin n) (value : Fin d) :
    let printed :=
      (malTsevFrameNormalizedShortTableProgram d operation).run
        (List.replicate n (), frames.map List.ofFn)
    physicalMalTsevWitnessQuery n printed.1.1 printed.1.2
      index.val value =
        malTsevFrameNormalizedQuery operation frames
          index value := by
  rw [malTsevFrameNormalizedShortTableProgram_run]
  exact physicalMalTsevWitnessQuery_normalizedFrameTable
    operation frames index value

/-- The printer's optional base row is the literal serialization of
the first supplied frame tuple, including the nullary case. -/
theorem malTsevFrameNormalizedShortTableProgram_base
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (frames : List (Fin n → Fin d)) :
    ((malTsevFrameNormalizedShortTableProgram d operation).run
      (List.replicate n (), frames.map List.ofFn)).2 =
        (frames.head?).map List.ofFn := by
  simp [malTsevFrameNormalizedShortTableProgram_run,
    malTsevFrameNormalizedShortTable,
    List.head?_map]

/-- The newly constructed frame-to-table printer feeds the already
checked physical Mal'tsev scan and decides relation membership. The
supplied frame, Mal'tsev identities, and relation preservation remain
explicit theorem hypotheses. -/
theorem malTsevFrameNormalizedPrinter_scan_eq_true_iff
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (frames : List (Fin n → Fin d))
    (hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames))
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (default : Fin d) (target : Fin n → Fin d) :
    let printed :=
      (malTsevFrameNormalizedShortTableProgram d operation).run
        (List.replicate n (), frames.map List.ofFn)
    (malTsevWitnessPhysicalScanProgram d default operation).run
      ((n, (List.ofFn target, printed.1)),
        (printed.2.isSome, printed.2.getD [])) = true ↔
          relation target := by
  let table := MalTsevFrame.toPrintedWitnessTable operation
    hmalTsev relation hpreserves frames hframe
  let printed :=
    (malTsevFrameNormalizedShortTableProgram d operation).run
      (List.replicate n (), frames.map List.ofFn)
  have hquery (index : Fin n) (value : Fin d) :
      table.query index value =
        physicalMalTsevWitnessQuery n printed.1.1 printed.1.2
          index.val value := by
    exact (malTsevFrameNormalizedShortTableProgram_query
      operation frames index value).symm
  have hbase : printed.2 = table.base.map List.ofFn := by
    exact malTsevFrameNormalizedShortTableProgram_base
      operation frames
  exact malTsevWitnessPhysicalScanProgram_eq_true_iff_core
    table printed.1.1 printed.1.2 hquery printed.2 hbase
      default operation hmalTsev hpreserves target

end SymPlGH.Complexity.Structured
