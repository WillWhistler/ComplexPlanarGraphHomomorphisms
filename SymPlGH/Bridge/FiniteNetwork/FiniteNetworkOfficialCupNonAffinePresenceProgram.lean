module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialAffineEquationRowsProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialNonAffineWireEquationsProgram
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairForce
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundZeroDomain
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid non-affine row-presence guard

The one-cup direct route rejects a present LP point if any non-affine
occurrence has no mass-one tuple row. This program checks exactly that
finite condition by scanning the filtered rows for each official
occurrence selected by the fixed non-affine masks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkOfficialCupNonAffinePresenceProgram := natBitEncoding
abbrev B_finiteNetworkOfficialCupNonAffinePresenceProgram := boolBitEncoding
abbrev FiniteNetworkOfficialCupNonAffinePresenceProgram.LN := listBitEncoding N_finiteNetworkOfficialCupNonAffinePresenceProgram
open FiniteNetworkOfficialCupNonAffinePresenceProgram
abbrev Row_finiteNetworkOfficialCupNonAffinePresenceProgram := prodBitEncoding N_finiteNetworkOfficialCupNonAffinePresenceProgram LN
abbrev Rows_finiteNetworkOfficialCupNonAffinePresenceProgram := listBitEncoding Row_finiteNetworkOfficialCupNonAffinePresenceProgram
abbrev FiniteNetworkOfficialCupNonAffinePresenceProgram.Label := prodBitEncoding B_finiteNetworkOfficialCupNonAffinePresenceProgram N_finiteNetworkOfficialCupNonAffinePresenceProgram
abbrev FiniteNetworkOfficialCupNonAffinePresenceProgram.IndexedLabel := prodBitEncoding N_finiteNetworkOfficialCupNonAffinePresenceProgram Label
abbrev QL_finiteNetworkOfficialCupNonAffinePresenceProgram := listBitEncoding ratBitEncoding
noncomputable abbrev Input_finiteNetworkOfficialCupNonAffinePresenceProgram {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialCupNonAffinePresenceProgram
abbrev PresenceInput := prodBitEncoding N_finiteNetworkOfficialCupNonAffinePresenceProgram Rows_finiteNetworkOfficialCupNonAffinePresenceProgram
abbrev GuardEntry := prodBitEncoding Rows_finiteNetworkOfficialCupNonAffinePresenceProgram IndexedLabel

/-- Check whether a supplied physical row list contains any row with
one given occurrence number. -/
noncomputable def rawCupOccurrenceRowPresentProgram :
    Program (ℕ × List (ℕ × List ℕ)) Bool
      PresenceInput B_finiteNetworkOfficialCupNonAffinePresenceProgram := by
  let vertex : Program _ ℕ PresenceInput N_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    projectFirst N_finiteNetworkOfficialCupNonAffinePresenceProgram Rows_finiteNetworkOfficialCupNonAffinePresenceProgram
  let rows : Program _ (List (ℕ × List ℕ))
      PresenceInput Rows_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    projectSecond N_finiteNetworkOfficialCupNonAffinePresenceProgram Rows_finiteNetworkOfficialCupNonAffinePresenceProgram
  let keys : Program _ (List ℕ) PresenceInput LN :=
    (mapFramedList (projectFirst N_finiteNetworkOfficialCupNonAffinePresenceProgram LN)).comp rows
  let index : Program _ ℕ PresenceInput N_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    (firstIndexFramedList N_finiteNetworkOfficialCupNonAffinePresenceProgram).comp (vertex.fanout keys)
  let length : Program _ ℕ PresenceInput N_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    (lengthFramedList N_finiteNetworkOfficialCupNonAffinePresenceProgram).comp keys
  exact lessThan.comp (index.fanout length)

/-- The presence test checks that a vertex has rows. -/
@[simp] theorem rawCupOccurrenceRowPresentProgram_run
    (vertex : ℕ) (rows : List (ℕ × List ℕ)) :
    rawCupOccurrenceRowPresentProgram.run (vertex, rows) =
      decide (vertex ∈ rows.map Prod.fst) := by
  simp only [rawCupOccurrenceRowPresentProgram, Program.comp_run,
    Program.fanout_run, mapFramedList_run, projectFirst_run,
    projectSecond_run, firstIndexFramedList_run,
    lengthFramedList_run, lessThan_run]
  have hkeys : List.map (projectFirst N_finiteNetworkOfficialCupNonAffinePresenceProgram LN).run rows =
      rows.map Prod.fst := by
    apply List.map_congr_left
    intro entry _
    exact projectFirst_run N_finiteNetworkOfficialCupNonAffinePresenceProgram LN entry
  rw [hkeys, List.length_map]
  have hidx : (rows.map Prod.fst).idxOf vertex < rows.length ↔
      vertex ∈ rows.map Prod.fst := by
    simpa only [List.length_map] using
      (List.idxOf_lt_length_iff (l := rows.map Prod.fst)
        (a := vertex))
  exact Bool.decide_congr hidx

/-- Check one numbered official coupon against the fixed classifier
and the filtered row list. Affine coupons pass without requiring a
mass-one row. -/
noncomputable def rawCupNonAffinePresenceEntryProgram
    (leftMask rightMask : List Bool) :
    Program (List (ℕ × List ℕ) × (ℕ × (Bool × ℕ)))
      Bool GuardEntry B_finiteNetworkOfficialCupNonAffinePresenceProgram := by
  let rows : Program _ (List (ℕ × List ℕ)) GuardEntry Rows_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    projectFirst Rows_finiteNetworkOfficialCupNonAffinePresenceProgram IndexedLabel
  let indexed : Program _ (ℕ × (Bool × ℕ))
      GuardEntry IndexedLabel :=
    projectSecond Rows_finiteNetworkOfficialCupNonAffinePresenceProgram IndexedLabel
  let vertex : Program _ ℕ GuardEntry N_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    (projectFirst N_finiteNetworkOfficialCupNonAffinePresenceProgram Label).comp indexed
  let label : Program _ (Bool × ℕ) GuardEntry Label :=
    (projectSecond N_finiteNetworkOfficialCupNonAffinePresenceProgram Label).comp indexed
  let mask : Program _ Bool GuardEntry B_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    (finiteNetworkFixedNonAffineLookupProgram
      leftMask rightMask).comp label
  let present : Program _ Bool GuardEntry B_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    rawCupOccurrenceRowPresentProgram.comp
      (vertex.fanout rows)
  let pass : Program _ Bool GuardEntry B_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    constant GuardEntry B_finiteNetworkOfficialCupNonAffinePresenceProgram true
  exact (selectByBool B_finiteNetworkOfficialCupNonAffinePresenceProgram).comp
    (mask.fanout (present.fanout pass))

/-- The presence entry test checks a non-affine vertex for rows. -/
@[simp] theorem rawCupNonAffinePresenceEntryProgram_run
    (leftMask rightMask : List Bool)
    (rows : List (ℕ × List ℕ))
    (vertex : ℕ) (label : Bool × ℕ) :
    (rawCupNonAffinePresenceEntryProgram
      leftMask rightMask).run (rows, (vertex, label)) =
      (if finiteNetworkFixedNonAffineAt leftMask rightMask label
        then decide (vertex ∈ rows.map Prod.fst) else true) := by
  simp [rawCupNonAffinePresenceEntryProgram]

/-- Check the row-present branch of the fixed-palette direct solver
using only the official input and the supplied rational cup witness. -/
noncomputable def finiteNetworkOfficialCupNonAffinePresenceProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ) Bool (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P) B_finiteNetworkOfficialCupNonAffinePresenceProgram := by
  let plane : Program _ (PlaneInput P) (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P)
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) QL_finiteNetworkOfficialCupNonAffinePresenceProgram
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let labels : Program _ (List (Bool × ℕ)) (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P)
      (listBitEncoding Label) :=
    (ClosedLabelsUniform.program.comp erase).comp plane
  let indexed : Program _ (List (ℕ × (Bool × ℕ)))
      (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P) (listBitEncoding IndexedLabel) :=
    (enumerateFramedList Label).comp labels
  let rows : Program _ (List (ℕ × List ℕ))
      (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P) Rows_finiteNetworkOfficialCupNonAffinePresenceProgram :=
    finiteNetworkOfficialCupNonAffineRowsProgram
      P tables leftMask rightMask
  let flags : Program _ (List Bool) (Input_finiteNetworkOfficialCupNonAffinePresenceProgram P)
      (listBitEncoding B_finiteNetworkOfficialCupNonAffinePresenceProgram) :=
    (retainedWordRow
      (rawCupNonAffinePresenceEntryProgram
        leftMask rightMask)).comp
          (rows.fanout indexed)
  exact allBoolFramedListProgram.comp flags

/-- The presence program checks all non-affine vertices for rows. -/
@[simp] theorem finiteNetworkOfficialCupNonAffinePresenceProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupNonAffinePresenceProgram
      P tables leftMask rightMask).run (input, witness) =
      ((closedRawLabelRows input.val).mapIdx fun vertex label =>
        if finiteNetworkFixedNonAffineAt leftMask rightMask label
        then decide (vertex ∈
          ((finiteNetworkOfficialCupNonAffineRowsProgram
            P tables leftMask rightMask).run
              (input, witness)).map Prod.fst)
        else true).foldl (fun acc bit => acc && bit) true := by
  unfold finiteNetworkOfficialCupNonAffinePresenceProgram
  simp only [Program.comp, Function.comp_apply, Program.fanout_run,
    allBoolFramedListProgram_run, retainedWordRow_run,
    enumerateFramedList_run, projectFirst_run]
  change (((closedRawLabelRows input.val).mapIdx
      (fun vertex label => (vertex, label))).map
      (fun entry => (rawCupNonAffinePresenceEntryProgram
        leftMask rightMask).run
        (((finiteNetworkOfficialCupNonAffineRowsProgram
          P tables leftMask rightMask).run (input, witness)), entry))).foldl
        (fun acc bit => acc && bit) true = _
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  apply congrArg (fun values : List Bool =>
    values.foldl (fun acc bit => acc && bit) true)
  apply congrArg List.ofFn
  funext i
  simpa only [Function.comp_apply] using
    (rawCupNonAffinePresenceEntryProgram_run leftMask rightMask
      ((finiteNetworkOfficialCupNonAffineRowsProgram
        P tables leftMask rightMask).run (input, witness))
      i.val ((closedRawLabelRows input.val).get i))

end SymPlGH.Bridge
