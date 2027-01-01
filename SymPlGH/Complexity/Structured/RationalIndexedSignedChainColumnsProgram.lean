module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RationalNormalization

/-!
# Signed triangle-chain columns from variable indices

Each triangle annotation carries the index of its LP variable and a
rational orientation coefficient. One framed variable marker produces
one physical matrix column; its triangle entry is the coefficient
when the annotation names that variable, and zero otherwise.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalIndexedSignedChainColumnsProgram.N := natBitEncoding
open RationalIndexedSignedChainColumnsProgram
abbrev RationalIndexedSignedChainColumnsProgram.Q := ratBitEncoding
abbrev RationalIndexedSignedChainColumnsProgram.U := unitBitEncoding
abbrev RationalIndexedSignedChainColumnsProgram.Annotation := prodBitEncoding N Q
abbrev RationalIndexedSignedChainColumnsProgram.Annotations := listBitEncoding Annotation
abbrev RationalIndexedSignedChainColumnsProgram.Markers := listBitEncoding U
abbrev RationalIndexedSignedChainColumnsProgram.QL := listBitEncoding Q
abbrev RationalIndexedSignedChainColumnsProgram.QLL := listBitEncoding QL
abbrev RationalIndexedSignedChainColumnsProgram.CellInput := prodBitEncoding N Annotation

/-- One signed chain entry for a named LP variable and one triangle. -/
noncomputable def rationalIndexedSignedChainCellProgram :
    Program (ℕ × (ℕ × ℚ)) ℚ CellInput Q := by
  let coordinate := projectFirst N Annotation
  let annotation := projectSecond N Annotation
  let label := (projectFirst N Q).comp annotation
  let sign := (projectSecond N Q).comp annotation
  let same := equal.comp (coordinate.fanout label)
  let zero := constant CellInput Q 0
  exact (selectByBool Q).comp
    (same.fanout (sign.fanout zero))

/-- The cell is the sign when the coordinate equals the label and zero otherwise. -/
@[simp] theorem rationalIndexedSignedChainCellProgram_run
    (coordinate label : ℕ) (sign : ℚ) :
    rationalIndexedSignedChainCellProgram.run
        (coordinate, (label, sign)) =
      if coordinate = label then sign else 0 := by
  simp [rationalIndexedSignedChainCellProgram]

/-- Print one variable column over all supplied triangle annotations. -/
noncomputable def rationalIndexedSignedChainColumnProgram :
    Program (ℕ × List (ℕ × ℚ)) (List ℚ)
      (prodBitEncoding N Annotations) QL :=
  retainedWordRow rationalIndexedSignedChainCellProgram

/-- The column at a coordinate lists, per annotation, its sign when its label is the coordinate and
    zero otherwise. -/
@[simp] theorem rationalIndexedSignedChainColumnProgram_run
    (coordinate : ℕ) (annotations : List (ℕ × ℚ)) :
    rationalIndexedSignedChainColumnProgram.run
        (coordinate, annotations) =
      annotations.map fun annotation =>
        if coordinate = annotation.1 then annotation.2 else 0 := by
  simp [rationalIndexedSignedChainColumnProgram]

/-- Print all signed chain columns, one per framed LP variable. -/
noncomputable def rationalIndexedSignedChainColumnsProgram :
    Program (List (ℕ × ℚ) × List Unit)
      (List (List ℚ))
      (prodBitEncoding Annotations Markers) QLL := by
  let annotations := projectFirst Annotations Markers
  let markers := projectSecond Annotations Markers
  let indexed := (enumerateFramedList U).comp markers
  let indices := (mapFramedList
    (projectFirst N U)).comp indexed
  let client := rationalIndexedSignedChainColumnProgram.comp
    (swapProduct Annotations N)
  exact (retainedWordRow client).comp
    (annotations.fanout indices)

/-- Column `i` lists, for each annotation, its coefficient when its variable index is `i` and zero
    otherwise. -/
@[simp] theorem rationalIndexedSignedChainColumnsProgram_run
    (annotations : List (ℕ × ℚ))
    (markers : List Unit) :
    rationalIndexedSignedChainColumnsProgram.run
        (annotations, markers) =
      List.ofFn fun coordinate : Fin markers.length =>
        annotations.map fun annotation =>
          if coordinate.val = annotation.1 then annotation.2 else 0 := by
  simp [rationalIndexedSignedChainColumnsProgram,
    List.mapIdx_eq_ofFn]
  funext coordinate
  simp
  intro a b _
  rfl

end SymPlGH.Complexity.Structured
