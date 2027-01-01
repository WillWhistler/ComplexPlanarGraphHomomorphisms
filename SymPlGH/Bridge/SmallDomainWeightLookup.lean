module

public import SymPlGH.Bridge.CertifiedPaletteProduct
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelsUniform
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Fixed-palette lookup for small-domain row labels

Each side has a finite list of permitted signature weights. A physical
framed-list indexer selects by the row label, and the Boolean side tag
selects which fixed list to use. The output carries palette membership,
so it can feed the certified product fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable section

/-- The palette contains zero, used for an invalid label. -/
def paletteZero {d : ℕ} (P : Presentation d) : PaletteWeight P :=
  by
    classical
    exact ⟨0, Finset.mem_insert_self _ _⟩

/-- A reusable machine selecting a certified weight from either fixed side
list by a Boolean side tag and a natural-number label. -/
noncomputable def paletteSideLookupProgram {d : ℕ}
    (P : Presentation d)
    (left right : List (PaletteWeight P)) :
    Program (Bool × ℕ) (PaletteWeight P)
      ClosedLabelsUniform.labelEncoding (paletteWeightEncoding P) := by
  let W := paletteWeightEncoding P
  let L := listBitEncoding W
  let E := ClosedLabelsUniform.labelEncoding
  let index : Program (Bool × ℕ) ℕ E natBitEncoding :=
    projectSecond boolBitEncoding natBitEncoding
  let side : Program (Bool × ℕ) Bool E boolBitEncoding :=
    projectFirst boolBitEncoding natBitEncoding
  let leftValue : Program (Bool × ℕ) (PaletteWeight P) E W :=
    (selectFramedListGetD W (paletteZero P)).comp
      (index.fanout (constant E L left))
  let rightValue : Program (Bool × ℕ) (PaletteWeight P) E W :=
    (selectFramedListGetD W (paletteZero P)).comp
      (index.fanout (constant E L right))
  exact ((selectByBool W).comp
    (side.fanout (rightValue.fanout leftValue))).transport
      (fun input =>
        if input.1 then right[input.2]?.getD (paletteZero P)
        else left[input.2]?.getD (paletteZero P))
      (fun _ => rfl)

/-- The side lookup program reads the weight of a label on the given side. -/
@[simp] theorem paletteSideLookupProgram_run {d : ℕ}
    (P : Presentation d)
    (left right : List (PaletteWeight P))
    (side : Bool) (label : ℕ) :
    (paletteSideLookupProgram P left right).run (side, label) =
      if side then right[label]?.getD (paletteZero P)
      else left[label]?.getD (paletteZero P) := rfl

/-- The total singleton-domain lookup always returns a member of the
presentation's complete field palette. -/
def oneDomainPaletteWeight (P : Presentation 1)
    (side : Bool) (label : ℕ) : PaletteWeight P := by
  classical
  let weight :=
    if side then
      oneDomainLabelWeight P.palette.right label
    else
      oneDomainLabelWeight P.palette.left label
  refine ⟨weight, ?_⟩
  cases side
  · have h := oneDomainLabelWeight_mem_fieldSideValues
      P.palette.left label
    rcases Finset.mem_insert.mp h with hzero | hside
    · exact Finset.mem_insert.mpr (Or.inl hzero)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_union_left _ hside))
  · have h := oneDomainLabelWeight_mem_fieldSideValues
      P.palette.right label
    rcases Finset.mem_insert.mp h with hzero | hside
    · exact Finset.mem_insert.mpr (Or.inl hzero)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_union_right _ hside))

/-- The two fixed lookup arrays, in palette-label order. -/
def oneDomainLeftWeights (P : Presentation 1) :
    List (PaletteWeight P) :=
  List.ofFn (fun i : Fin P.palette.left.length =>
    oneDomainPaletteWeight P false i.val)

/-- The weights of the right signatures over a one-element domain. -/
def oneDomainRightWeights (P : Presentation 1) :
    List (PaletteWeight P) :=
  List.ofFn (fun i : Fin P.palette.right.length =>
    oneDomainPaletteWeight P true i.val)

/-- Indexed selection from the fixed arrays matches the total semantic
label lookup, including the zero fallback on invalid labels. -/
theorem oneDomainSideLookup_eq_weight
    (P : Presentation 1) (side : Bool) (label : ℕ) :
    (if side then oneDomainRightWeights P
      else oneDomainLeftWeights P)[label]?.getD (paletteZero P) =
        oneDomainPaletteWeight P side label := by
  cases side
  · apply Subtype.ext
    by_cases h : label < P.palette.left.length
    · simp [oneDomainLeftWeights, oneDomainPaletteWeight,
        oneDomainLabelWeight, paletteZero, h]
    · simp [oneDomainLeftWeights, oneDomainPaletteWeight,
        oneDomainLabelWeight, paletteZero, h]
  · apply Subtype.ext
    by_cases h : label < P.palette.right.length
    · simp [oneDomainRightWeights, oneDomainPaletteWeight,
        oneDomainLabelWeight, paletteZero, h]
    · simp [oneDomainRightWeights, oneDomainPaletteWeight,
        oneDomainLabelWeight, paletteZero, h]

/-- Exact certified singleton-domain weight lookup on a side-label pair. -/
noncomputable def oneDomainWeightLookupProgram
    (P : Presentation 1) :
    Program (Bool × ℕ) (PaletteWeight P)
      ClosedLabelsUniform.labelEncoding (paletteWeightEncoding P) :=
  (paletteSideLookupProgram P
    (oneDomainLeftWeights P) (oneDomainRightWeights P)).transport
      (fun input => oneDomainPaletteWeight P input.1 input.2)
      (fun input => by
        rcases input with ⟨side, label⟩
        cases side with
        | false =>
            simpa using oneDomainSideLookup_eq_weight P false label
        | true =>
            simpa using oneDomainSideLookup_eq_weight P true label)

/-- `oneDomainWeightLookupProgram` computes `oneDomainPaletteWeight`. -/
@[simp] theorem oneDomainWeightLookupProgram_run
    (P : Presentation 1) (side : Bool) (label : ℕ) :
    (oneDomainWeightLookupProgram P).run (side, label) =
      oneDomainPaletteWeight P side label := rfl

/-- Compute the exact singleton-domain product directly from an arbitrary
raw code. The code's port arrays are ignored, as justified by the separate
Holant semantic theorem for legal instances. -/
noncomputable def oneDomainRawProductProgram
    (P : Presentation 1) :
    Program RawCode P.K rawCodeBitEncoding P.bitEncoding :=
  ((certifiedPaletteListProductProgram P).comp
    ((mapFramedList (oneDomainWeightLookupProgram P)).comp
      ClosedLabelsUniform.program)).transport
        (fun code =>
          ((code.left.map
            (fun row => oneDomainLabelWeight P.palette.left row.label)) ++
           (code.right.map
            (fun row => oneDomainLabelWeight P.palette.right row.label))).prod)
        (fun code => by
          simp only [Program.comp_run,
            certifiedPaletteListProductProgram_run,
            mapFramedList_run]
          have hlookup (label : Bool × ℕ) :
              (oneDomainWeightLookupProgram P).run label =
                oneDomainPaletteWeight P label.1 label.2 := by
            rcases label with ⟨side, label⟩
            exact oneDomainWeightLookupProgram_run P side label
          change ((closedRawLabelRows code).map
            (oneDomainWeightLookupProgram P).run |>.map Subtype.val).prod = _
          rw [List.map_map]
          simp only [Function.comp_def, hlookup]
          simp [closedRawLabelRows, List.map_append, List.map_map,
            Function.comp_def,
            List.prod_append, oneDomainPaletteWeight])

/-- The one-domain product program multiplies the label weights of all rows. -/
@[simp] theorem oneDomainRawProductProgram_run
    (P : Presentation 1) (code : RawCode) :
    (oneDomainRawProductProgram P).run code =
      ((code.left.map
        (fun row => oneDomainLabelWeight P.palette.left row.label)) ++
       (code.right.map
        (fun row => oneDomainLabelWeight P.palette.right row.label))).prod :=
  rfl

/-- The total empty-domain lookup also belongs to the fixed palette. -/
def zeroDomainPaletteWeight (P : Presentation 0)
    (side : Bool) (label : ℕ) : PaletteWeight P := by
  classical
  let weight :=
    if side then
      zeroDomainLabelWeight P.palette.right label
    else
      zeroDomainLabelWeight P.palette.left label
  refine ⟨weight, ?_⟩
  cases side
  · have h := zeroDomainLabelWeight_mem_fieldSideValues
      P.palette.left label
    rcases Finset.mem_insert.mp h with hzero | hside
    · exact Finset.mem_insert.mpr (Or.inl hzero)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_union_left _ hside))
  · have h := zeroDomainLabelWeight_mem_fieldSideValues
      P.palette.right label
    rcases Finset.mem_insert.mp h with hzero | hside
    · exact Finset.mem_insert.mpr (Or.inl hzero)
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_union_right _ hside))

/-- The weights of the left signatures over the empty domain. -/
def zeroDomainLeftWeights (P : Presentation 0) :
    List (PaletteWeight P) :=
  List.ofFn (fun i : Fin P.palette.left.length =>
    zeroDomainPaletteWeight P false i.val)

/-- The weights of the right signatures over the empty domain. -/
def zeroDomainRightWeights (P : Presentation 0) :
    List (PaletteWeight P) :=
  List.ofFn (fun i : Fin P.palette.right.length =>
    zeroDomainPaletteWeight P true i.val)

/-- The zero-domain lookup returns the zero-domain weight of the label. -/
theorem zeroDomainSideLookup_eq_weight
    (P : Presentation 0) (side : Bool) (label : ℕ) :
    (if side then zeroDomainRightWeights P
      else zeroDomainLeftWeights P)[label]?.getD (paletteZero P) =
        zeroDomainPaletteWeight P side label := by
  cases side
  · apply Subtype.ext
    by_cases h : label < P.palette.left.length
    · simp [zeroDomainLeftWeights, zeroDomainPaletteWeight,
        zeroDomainLabelWeight, paletteZero, h]
    · simp [zeroDomainLeftWeights, zeroDomainPaletteWeight,
        zeroDomainLabelWeight, paletteZero, h]
  · apply Subtype.ext
    by_cases h : label < P.palette.right.length
    · simp [zeroDomainRightWeights, zeroDomainPaletteWeight,
        zeroDomainLabelWeight, paletteZero, h]
    · simp [zeroDomainRightWeights, zeroDomainPaletteWeight,
        zeroDomainLabelWeight, paletteZero, h]

/-- Exact certified empty-domain weight lookup on a side-label pair. -/
noncomputable def zeroDomainWeightLookupProgram
    (P : Presentation 0) :
    Program (Bool × ℕ) (PaletteWeight P)
      ClosedLabelsUniform.labelEncoding (paletteWeightEncoding P) :=
  (paletteSideLookupProgram P
    (zeroDomainLeftWeights P) (zeroDomainRightWeights P)).transport
      (fun input => zeroDomainPaletteWeight P input.1 input.2)
      (fun input => by
        rcases input with ⟨side, label⟩
        cases side with
        | false =>
            simpa using zeroDomainSideLookup_eq_weight P false label
        | true =>
            simpa using zeroDomainSideLookup_eq_weight P true label)

/-- `zeroDomainWeightLookupProgram` computes `zeroDomainPaletteWeight`. -/
@[simp] theorem zeroDomainWeightLookupProgram_run
    (P : Presentation 0) (side : Bool) (label : ℕ) :
    (zeroDomainWeightLookupProgram P).run (side, label) =
      zeroDomainPaletteWeight P side label := rfl

/-- Product of all selected nullary weights in an empty-domain raw code.
The positive-edge branch is handled by the full evaluator. -/
noncomputable def zeroDomainRawProductProgram
    (P : Presentation 0) :
    Program RawCode P.K rawCodeBitEncoding P.bitEncoding :=
  ((certifiedPaletteListProductProgram P).comp
    ((mapFramedList (zeroDomainWeightLookupProgram P)).comp
      ClosedLabelsUniform.program)).transport
        (fun code =>
          ((code.left.map
            (fun row => zeroDomainLabelWeight P.palette.left row.label)) ++
           (code.right.map
            (fun row => zeroDomainLabelWeight P.palette.right row.label))).prod)
        (fun code => by
          simp only [Program.comp_run,
            certifiedPaletteListProductProgram_run,
            mapFramedList_run]
          have hlookup (label : Bool × ℕ) :
              (zeroDomainWeightLookupProgram P).run label =
                zeroDomainPaletteWeight P label.1 label.2 := by
            rcases label with ⟨side, label⟩
            exact zeroDomainWeightLookupProgram_run P side label
          change ((closedRawLabelRows code).map
            (zeroDomainWeightLookupProgram P).run |>.map Subtype.val).prod = _
          rw [List.map_map]
          simp only [Function.comp_def, hlookup]
          simp [closedRawLabelRows, List.map_append, List.map_map,
            Function.comp_def, List.prod_append,
            zeroDomainPaletteWeight])

/-- The zero-domain product program multiplies the zero-domain label weights of all rows. -/
@[simp] theorem zeroDomainRawProductProgram_run
    (P : Presentation 0) (code : RawCode) :
    (zeroDomainRawProductProgram P).run code =
      ((code.left.map
        (fun row => zeroDomainLabelWeight P.palette.left row.label)) ++
       (code.right.map
        (fun row => zeroDomainLabelWeight P.palette.right row.label))).prod :=
  rfl

end

end SymPlGH.Bridge
