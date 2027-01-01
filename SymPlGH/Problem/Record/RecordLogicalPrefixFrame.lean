module

public import SymPlGH.Problem.Record.RecordSharedLabelFrame
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Ordered logical variables in an occurrence frame

Choose one occurrence per logical variable and place these
representatives at the beginning of the chart. Once all repeated
occurrences are tied, projecting to that prefix keeps its order
and its common-prefix witnesses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d n m : ℕ}

local notation "M" => listBitEncoding unitBitEncoding
local notation "Row" => listBitEncoding (finBitEncoding d)
local notation "R" => listBitEncoding Row
local notation "Frame" => prodBitEncoding M R

/-- Project a relation to the displayed prefix of its coordinates. -/
def OrderedPrefixRelation (inside : n ≤ m) (relation : (Fin m → Fin d) → Prop)
    (pre : Fin n → Fin d) : Prop :=
  ∃ full, relation full ∧ ∀ i : Fin n, full (Fin.castLE inside i) = pre i

/-- The ordered prefix of a Mal'tsev frame is a frame for the ordered prefix relation. -/
theorem orderedPrefixRelation_isFrame (inside : n ≤ m) {relation frame : (Fin m → Fin d) → Prop}
    (hasFrame : MalTsevFrame relation frame) :
    MalTsevFrame (OrderedPrefixRelation inside relation) (OrderedPrefixRelation inside frame) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro pre ⟨full, member, same⟩
    exact ⟨full, hasFrame.subset full member, same⟩
  · rintro pre ⟨full, member, _⟩
    obtain ⟨witness, actual⟩ := hasFrame.nonempty_of_nonempty full member
    exact ⟨fun i => witness (Fin.castLE inside i), witness, actual, fun _ => rfl⟩
  · rintro index first second ⟨x, rx, hx⟩ ⟨y, ry, hy⟩ same
    let i := Fin.castLE inside index
    have xeq (j : Fin m) (before : j.val < i.val) : x j = y j := by
      let k : Fin n := ⟨j.val, before.trans index.isLt⟩
      have belongs : j = Fin.castLE inside k := Fin.ext rfl
      rw [belongs, hx, hy]
      exact same k before
    obtain ⟨a, b, ha, hb, atA, atB, earlier⟩ := hasFrame.commonPrefix i x y rx ry xeq
    refine ⟨fun j => a (Fin.castLE inside j), fun j => b (Fin.castLE inside j),
      ⟨a, ha, fun _ => rfl⟩, ⟨b, hb, fun _ => rfl⟩,
      atA.trans (hx index), atB.trans (hy index), ?_⟩
    exact fun j before => earlier (Fin.castLE inside j) before

/-- Keep the same prefix of the marker word and of every printed row. -/
def recordLogicalPrefixFrameProgram :
    Program (ℕ × (List Unit × List (List (Fin d)))) (List Unit × List (List (Fin d)))
      (prodBitEncoding natBitEncoding Frame) Frame := by
  let count := projectFirst natBitEncoding Frame
  let frame := projectSecond natBitEncoding Frame
  let markers := (projectFirst M R).comp frame
  let values := (projectSecond M R).comp frame
  let prefixMarkers := (takeFramedList unitBitEncoding).comp (count.fanout markers)
  let prefixRows := (retainedWordRow (takeFramedList (finBitEncoding d))).comp (count.fanout values)
  exact prefixMarkers.fanout prefixRows

/-- The logical prefix frame program truncates the markers and every row to the first `count`
    entries. -/
theorem recordLogicalPrefixFrameProgram_run (count : ℕ) (markers : List Unit) (rows : List (List (Fin d))) :
    (recordLogicalPrefixFrameProgram (d := d)).run (count, (markers, rows)) =
      (markers.take count, rows.map (fun row => row.take count)) := by
  simp only [recordLogicalPrefixFrameProgram, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, takeFramedList_run, retainedWordRow_run]

private theorem take_prefix_ofFn (inside : n ≤ m) (full : Fin m → Fin d) :
    (List.ofFn full).take n = List.ofFn (fun i : Fin n => full (Fin.castLE inside i)) := by
  apply List.ext_getElem
  · simp [List.length_take, min_eq_left inside]
  · intro i hleft hright
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl

/-- A prefix of the output frame represents every feasible partial
assignment of the prefix relation. No projection over arbitrary
coordinate orders is used. -/
theorem recordLogicalPrefixFrameProgram_isFrame (inside : n ≤ m)
    (relation : (Fin m → Fin d) → Prop) (markers : List Unit) (rows : List (List (Fin d)))
    (rowSize : ∀ row ∈ rows, row.length = m)
    (frame : MalTsevFrame relation (fun full => List.ofFn full ∈ rows)) :
    MalTsevFrame (OrderedPrefixRelation inside relation)
      (fun pre => List.ofFn pre ∈ ((recordLogicalPrefixFrameProgram (d := d)).run (n, (markers, rows))).2) := by
  have projected := orderedPrefixRelation_isFrame inside frame
  have same : (fun pre => List.ofFn pre ∈ ((recordLogicalPrefixFrameProgram (d := d)).run (n, (markers, rows))).2) =
      OrderedPrefixRelation inside (fun full => List.ofFn full ∈ rows) := by
    funext pre
    apply propext
    simp only [recordLogicalPrefixFrameProgram_run, List.mem_map, OrderedPrefixRelation]
    constructor
    · rintro ⟨row, member, read⟩
      let full : Fin m → Fin d := Encoding.Table.entry row (rowSize row member)
      have written : List.ofFn full = row := Encoding.Table.ofFn_entry _ _
      have same : (fun i : Fin n => full (Fin.castLE inside i)) = pre := by
        apply List.ofFn_injective
        rw [← take_prefix_ofFn, written, read]
      exact ⟨full, written.symm ▸ member, congrFun same⟩
    · rintro ⟨full, member, read⟩
      exact ⟨List.ofFn full, member, (take_prefix_ofFn inside full).trans (congrArg List.ofFn (funext read))⟩
  rw [same]
  exact projected

end SymPlGH.Record
