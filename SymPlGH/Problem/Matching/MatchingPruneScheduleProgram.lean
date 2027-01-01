module

public import SymPlGH.Problem.Matching.MatchingRawCodeMaskedSkewProgram
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Physical schedule for bounded matching self-reduction

The number of right rows pays for every edge identifier and every sweep
marker. One extra marker gives `e + 1` sweeps. The printed schedule has
`e * (e + 1)` entries, without trusting a binary count in the input.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingPruneScheduleProgram := natBitEncoding
abbrev MatchingPruneScheduleProgram.B := boolBitEncoding
open MatchingPruneScheduleProgram
abbrev MatchingPruneScheduleProgram.U := unitBitEncoding
abbrev MatchingPruneScheduleProgram.rowEncoding := numericRowBitEncoding
abbrev MatchingPruneScheduleProgram.outputEncoding :=
  prodBitEncoding (listBitEncoding B)
    (listBitEncoding N_matchingPruneScheduleProgram)

/-- The program printing the schedule of the matching self-reduction. -/
noncomputable def numericMatchingPruneScheduleProgram :
    Program NumericCode (List Bool × List ℕ)
      numericCodeBitEncoding outputEncoding := by
  let right : Program NumericCode (List NumericRow)
      numericCodeBitEncoding
      (listBitEncoding rowEncoding) :=
    numericSideProgram true
  let indexed : Program NumericCode (List (ℕ × NumericRow))
      numericCodeBitEncoding
      (listBitEncoding (prodBitEncoding N_matchingPruneScheduleProgram rowEncoding)) :=
    (enumerateFramedList rowEncoding).comp right
  let indices : Program NumericCode (List ℕ)
      numericCodeBitEncoding (listBitEncoding N_matchingPruneScheduleProgram) :=
    (mapFramedList (projectFirst N_matchingPruneScheduleProgram rowEncoding)).comp indexed
  let markers : Program NumericCode (List Unit)
      numericCodeBitEncoding (listBitEncoding U) :=
    (mapFramedList
      (constant rowEncoding U ())).comp right
  let extra : Program NumericCode (List Unit)
      numericCodeBitEncoding (listBitEncoding U) :=
    constant numericCodeBitEncoding
      (listBitEncoding U) [()]
  let markersPlusOne : Program NumericCode (List Unit)
      numericCodeBitEncoding (listBitEncoding U) :=
    (appendFramedList U).comp (markers.fanout extra)
  let keep : Program NumericCode (List Bool)
      numericCodeBitEncoding (listBitEncoding B) :=
    (mapFramedList
      (constant rowEncoding B true)).comp right
  let schedule : Program NumericCode (List ℕ)
      numericCodeBitEncoding (listBitEncoding N_matchingPruneScheduleProgram) :=
    (repeatFramedListByMarkers N_matchingPruneScheduleProgram).comp
      (indices.fanout markersPlusOne)
  exact keep.fanout schedule

/-- The numeric prune schedule program returns an all-true mask together with one more than the
    number of right rows copies of the list of right row indices. -/
@[simp] theorem numericMatchingPruneScheduleProgram_run
    (code : NumericCode) :
    numericMatchingPruneScheduleProgram.run code =
      (List.replicate code.2.2.length true,
        (List.replicate (code.2.2.length + 1)
          (List.range code.2.2.length)).flatten) := by
  have hkeep : (constant rowEncoding B true).run =
      fun _ : NumericRow => true := by
    funext row
    rfl
  have hindex : (projectFirst N_matchingPruneScheduleProgram rowEncoding).run =
      Prod.fst := by
    funext pair
    rfl
  simp [numericMatchingPruneScheduleProgram,
    numericSideProgram, hkeep, hindex,
    List.mapIdx_eq_ofFn,
    List.ofFn_eq_map, Function.comp_def,
    List.map_coe_finRange_eq_range]

/-- Public RawCode transport preserves the schedule bits exactly. -/
noncomputable def rawCodeMatchingPruneScheduleProgram :
    Program RawCode (List Bool × List ℕ)
      rawCodeBitEncoding outputEncoding where
  run code := numericMatchingPruneScheduleProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (raw := numericMatchingPruneScheduleProgram.outputSize)
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericMatchingPruneScheduleProgram.run)
      (function := fun code : RawCode =>
        numericMatchingPruneScheduleProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (raw := numericMatchingPruneScheduleProgram.polytime)
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericMatchingPruneScheduleProgram.run)
      (function := fun code : RawCode =>
        numericMatchingPruneScheduleProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl

/-- The raw-code prune schedule program returns an all-true mask together with one more than the
    number of right rows copies of the list of right row indices. -/
@[simp] theorem rawCodeMatchingPruneScheduleProgram_run
    (code : RawCode) :
    rawCodeMatchingPruneScheduleProgram.run code =
      (List.replicate code.right.length true,
        (List.replicate (code.right.length + 1)
          (List.range code.right.length)).flatten) := by
  simp [rawCodeMatchingPruneScheduleProgram,
    RawCode.toNumeric]

end SymPlGH.Problem.Matching
