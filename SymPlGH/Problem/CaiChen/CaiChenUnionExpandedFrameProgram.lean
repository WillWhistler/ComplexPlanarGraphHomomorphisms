module

public import SymPlGH.Problem.CaiChen.CaiChenUnionAnchorExtensionProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram

/-!
# A source-paid frame for a union of Mal'tsev relations

Each supplied frame row is retained as an anchor. For each anchor,
coordinate and domain value, the anchor-extension program tries to
print a full row with the anchor's earlier prefix and that value.
All successful rows are retained. The number of queries is the
product of three physically bounded list lengths.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenUnionExpandedFrameProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenUnionExpandedFrameProgram (d : ℕ) := listBitEncoding (F_caiChenUnionExpandedFrameProgram d)
abbrev Rows_caiChenUnionExpandedFrameProgram (d : ℕ) := listBitEncoding (Row_caiChenUnionExpandedFrameProgram d)
abbrev Markers_caiChenUnionExpandedFrameProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenUnionExpandedFrameProgram (d : ℕ) := List Unit × List (List (Fin d))
abbrev CaiChenUnionExpandedFrameProgram.StateEncoding (d : ℕ) :=
  prodBitEncoding Markers_caiChenUnionExpandedFrameProgram (Rows_caiChenUnionExpandedFrameProgram d)
open CaiChenUnionExpandedFrameProgram
abbrev CaiChenUnionExpandedFrameProgram.States (d : ℕ) :=
  listBitEncoding (StateEncoding d)
abbrev AnchorKey (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenUnionExpandedFrameProgram d)
abbrev Candidate_caiChenUnionExpandedFrameProgram (d : ℕ) :=
  prodBitEncoding (AnchorKey d) (F_caiChenUnionExpandedFrameProgram d)
abbrev Input_caiChenUnionExpandedFrameProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenUnionExpandedFrameProgram (States d)

/-- The ordered, physically enumerable candidates. The finite
domain is fixed when the program is built. -/
def unionAnchorCandidates (d : ℕ)
    (markers : List Unit) (anchors : List (List (Fin d))) :
    List ((ℕ × List (Fin d)) × Fin d) :=
  ((List.range markers.length).flatMap fun index =>
    anchors.map fun anchor => (index, anchor)).flatMap
      fun key => (List.finRange d).map fun value =>
        (key, value)

/-- Retain the physical constituent rows and every successful
anchored extension. The program below computes exactly this list. -/
noncomputable def unionExpandedFrameRows (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (states : List (State_caiChenUnionExpandedFrameProgram d)) :
    List (List (Fin d)) :=
  let anchors := states.flatMap (·.2)
  anchors ++
    ((unionAnchorCandidates d markers anchors).map fun candidate =>
      (unionAnchorExtensionProgram d fallback operation).run
        (candidate, states)).filterMap id

/-- Print the complete expanded frame by three framed-list sweeps
and the costed anchor extension client. -/
noncomputable def unionExpandedFrameProgram
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (List Unit × List (State_caiChenUnionExpandedFrameProgram d))
      (List (List (Fin d)))
      (Input_caiChenUnionExpandedFrameProgram d) (Rows_caiChenUnionExpandedFrameProgram d) := by
  let In := Input_caiChenUnionExpandedFrameProgram d
  let Ss := States d
  let Rs := Rows_caiChenUnionExpandedFrameProgram d
  let R := Row_caiChenUnionExpandedFrameProgram d
  let K := AnchorKey d
  let C := Candidate_caiChenUnionExpandedFrameProgram d
  let markers : Program _ _ In Markers_caiChenUnionExpandedFrameProgram :=
    projectFirst Markers_caiChenUnionExpandedFrameProgram Ss
  let states : Program _ _ In Ss :=
    projectSecond Markers_caiChenUnionExpandedFrameProgram Ss
  let anchors : Program _ _ In Rs :=
    (flattenFramedList R).comp
      ((mapFramedList (projectSecond Markers_caiChenUnionExpandedFrameProgram Rs)).comp states)
  let indices : Program _ _ In
      (listBitEncoding natBitEncoding) :=
    malTsevFrameCoordinateIndicesProgram.comp markers
  let keys : Program _ _ In (listBitEncoding K) :=
    (cartesianFramedList natBitEncoding R).comp
      (indices.fanout anchors)
  let values : Program _ _ In (listBitEncoding (F_caiChenUnionExpandedFrameProgram d)) :=
    constant In (listBitEncoding (F_caiChenUnionExpandedFrameProgram d)) (List.finRange d)
  let candidates : Program _ _ In (listBitEncoding C) :=
    (cartesianFramedList K (F_caiChenUnionExpandedFrameProgram d)).comp
      (keys.fanout values)
  let query : Program _ _
      (prodBitEncoding Ss C) (optionBitEncoding R) :=
    (unionAnchorExtensionProgram d fallback operation).comp
      (swapProduct Ss C)
  let extensions : Program _ _ In Rs :=
    (compactOptionFramedList R []).comp
      ((retainedWordRow query).comp
        (states.fanout candidates))
  exact (appendFramedList R).comp
    (anchors.fanout extensions)

/-- The union frame program computes the expanded frame of a union of Mal'tsev relations. -/
@[simp] theorem unionExpandedFrameProgram_run
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (states : List (State_caiChenUnionExpandedFrameProgram d)) :
    (unionExpandedFrameProgram d fallback operation).run
      (markers, states) =
        unionExpandedFrameRows d fallback operation
          markers states := by
  simp only [unionExpandedFrameProgram,
    Program.comp_run, appendFramedList_run,
    Program.fanout_run, flattenFramedList_run,
    mapFramedList_run, projectSecond_run,
    projectFirst_run, cartesianFramedList_run,
    malTsevFrameCoordinateIndicesProgram_run,
    constant_run, retainedWordRow_run,
    compactOptionFramedList_run, swapProduct_run]
  rfl

/-- At most one extension is retained per physical candidate. -/
theorem unionExpandedFrameRows_length_le
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (states : List (State_caiChenUnionExpandedFrameProgram d)) :
    (unionExpandedFrameRows d fallback operation
      markers states).length ≤
        (states.flatMap (·.2)).length +
          markers.length * (states.flatMap (·.2)).length * d := by
  let anchors := states.flatMap (·.2)
  have hfilter :
      (((unionAnchorCandidates d markers anchors).map
        fun candidate =>
          (unionAnchorExtensionProgram d fallback operation).run
            (candidate, states)).filterMap id).length ≤
        (unionAnchorCandidates d markers anchors).length := by
    exact (List.length_filterMap_le _ _).trans_eq
      (List.length_map _)
  have hcandidates :
      (unionAnchorCandidates d markers anchors).length =
        markers.length * anchors.length * d := by
    simp [unionAnchorCandidates, List.length_flatMap,
      Nat.mul_assoc]
  simpa [unionExpandedFrameRows, anchors, hcandidates]
    using Nat.add_le_add_left hfilter anchors.length

end SymPlGH.Problem.CaiChen
