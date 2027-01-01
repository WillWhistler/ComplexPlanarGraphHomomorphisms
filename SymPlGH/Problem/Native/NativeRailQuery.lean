module

public import SymPlGH.Problem.Native.NativeRailRows
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette

/-!
# Fielded inputs at the placed native rail addresses

The graph witness is for the exact gathered incidence list. The
renderer keeps the complete original mark words at their numbered
vertices. A closed query additionally needs the residue law at
every vertex, including those exposed in an open placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- Read a grade from the encoded palette label. -/
def encodedMarkGrade {n : ℕ} (grade : Fin n → ℕ) (label : ℕ) : ℕ :=
  if inside : label < n then grade ⟨label,inside⟩ else 0

private theorem numericGrade_marks {n : ℕ} (grade : Fin n → ℕ) (marks : List (Fin n)) :
    (marks.map Fin.val).map (encodedMarkGrade grade) = marks.map grade := by
  rw [List.map_map]
  apply List.map_congr_left
  intro mark _
  exact dite_eq_left mark.isLt

/-- The exact incidence list is plane, with original labels in
range on their respective shores. -/
structure FieldedGeometry (P : Presentation l r) (layout : NativeRailPlacement) : Prop where
  plane : ∃ h : layout.graph.Valid, (layout.graph.toGraph h).IsPlane
  leftBounds : ∀ row ∈ layout.markRows false, ∀ label ∈ row.2, label < P.leftFields.length
  rightBounds : ∀ row ∈ layout.markRows true, ∀ label ∈ row.2, label < P.rightFields.length

/-- Rail placements that are legal fielded layouts. -/
abbrev FieldedLayout (P : Presentation l r) := {layout : NativeRailPlacement // FieldedGeometry P layout}

/-- The bit encoding of `FieldedLayout P`. -/
abbrev fieldedLayoutBits (P : Presentation l r) : BitEncoding (FieldedLayout P) :=
  BitEncoding.restrict nativeRailPlacementBits (FieldedGeometry P)

/-- The two tests count every addressed mark occurrence modulo the
original shore order. The actual plane graph uses all placed edges. -/
structure Legal (layout : NativeRailPlacement) : Prop where
  plane : ∃ h : layout.graph.Valid, (layout.graph.toGraph h).IsPlane
  leftBounds : ∀ row ∈ layout.markRows false, ∀ label ∈ row.2, label < P.leftFields.length
  rightBounds : ∀ row ∈ layout.markRows true, ∀ label ∈ row.2, label < P.rightFields.length
  left_grade : ∀ v : Fin layout.graph.leftVertices,
    ((layout.marksAt false v.val).map (encodedMarkGrade R.left_grade)).sum % R.leftOrder =
      layout.graph.leftDegree v % R.leftOrder
  right_grade : ∀ v : Fin layout.graph.rightVertices,
    ((layout.marksAt true v.val).map (encodedMarkGrade R.right_grade)).sum % R.rightOrder =
      layout.graph.rightDegree v % R.rightOrder

/-- Legal rail placements. -/
abbrev Certified := {layout : NativeRailPlacement // Legal R layout}
/-- The bit encoding of `Certified R`. -/
abbrev certifiedBits : BitEncoding (Certified R) := BitEncoding.restrict nativeRailPlacementBits (Legal R)

theorem marksAt_inRange {layout : NativeRailPlacement} {right : Bool} {n : ℕ}
    (bounds : ∀ row ∈ layout.markRows right, ∀ label ∈ row.2, label < n)
    (v : ℕ) (label : ℕ) (member : label ∈ layout.marksAt right v) : label < n := by
  obtain ⟨row,source,kept⟩ := List.mem_flatMap.mp member
  exact bounds row (List.mem_filter.mp source).1 label kept

def closedLayout (input : Certified R) : FieldedLayout P :=
  ⟨input.val,input.property.plane,input.property.leftBounds,input.property.rightBounds⟩

def NativeRailQuery.canonical (P : Presentation l r) (input : FieldedLayout P) : CertifiedFieldedRecord P := by
  let layout := input.val
  let graph : PlaneInput := ⟨layout.graph,input.property.plane⟩
  refine ⟨(graph,layout.allMarks false,layout.allMarks true),?_,?_,?_,?_⟩
  · change ((List.range layout.1.1).map (layout.marksAt false)).length = layout.1.1
    rw [List.length_map,List.length_range]
  · change ((List.range layout.1.2).map (layout.marksAt true)).length = layout.1.2
    rw [List.length_map,List.length_range]
  · intro word item label member
    obtain ⟨v,_,same⟩ := List.mem_map.mp item
    exact marksAt_inRange input.property.leftBounds v label (same ▸ member)
  · intro word item label member
    obtain ⟨v,_,same⟩ := List.mem_map.mp item
    exact marksAt_inRange input.property.rightBounds v label (same ▸ member)
open NativeRailQuery

private theorem mark_address_read {layout : NativeRailPlacement} (right : Bool) (v : ℕ)
    (inside : v < (if right then layout.1.2 else layout.1.1)) :
    (layout.allMarks right)[v]? = some (layout.marksAt right v) := by
  unfold allMarks
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using inside),List.getElem_range]
  rfl

private theorem canonical_leftWord (P : Presentation l r) (input : FieldedLayout P)
    (v : Fin input.val.graph.leftVertices) :
    ((canonical P input).toFieldedInput.leftMarks v).map Fin.val = input.val.marksAt false v.val := by
  have raw := congrArg (fun rec => rec.2.1[v.val]?) ((canonical P input).toFieldedInput_publicRecord)
  change (List.ofFn fun j : Fin input.val.graph.leftVertices =>
    ((canonical P input).toFieldedInput.leftMarks j).map Fin.val)[v.val]? =
      (input.val.allMarks false)[v.val]? at raw
  rw [List.getElem?_ofFn,dite_eq_left v.isLt,mark_address_read false v.val v.isLt] at raw
  exact Option.some.inj raw

private theorem canonical_rightWord (P : Presentation l r) (input : FieldedLayout P)
    (v : Fin input.val.graph.rightVertices) :
    ((canonical P input).toFieldedInput.rightMarks v).map Fin.val = input.val.marksAt true v.val := by
  have raw := congrArg (fun rec => rec.2.2[v.val]?) ((canonical P input).toFieldedInput_publicRecord)
  change (List.ofFn fun j : Fin input.val.graph.rightVertices =>
    ((canonical P input).toFieldedInput.rightMarks j).map Fin.val)[v.val]? =
      (input.val.allMarks true)[v.val]? at raw
  rw [List.getElem?_ofFn,dite_eq_left v.isLt,mark_address_read true v.val v.isLt] at raw
  exact Option.some.inj raw

theorem canonical_legal (input : Certified R) : R.Law (canonical P (closedLayout R input)).toFieldedInput := by
  constructor
  · intro v
    let marks := (canonical P (closedLayout R input)).toFieldedInput.leftMarks v
    have read : (marks.map Fin.val).map (encodedMarkGrade R.left_grade) =
        (input.val.marksAt false v.val).map (encodedMarkGrade R.left_grade) :=
      congrArg (List.map (encodedMarkGrade R.left_grade)) (canonical_leftWord P (closedLayout R input) v)
    rw [numericGrade_marks] at read
    exact (congrArg (fun grades => grades.sum % R.leftOrder) read).trans (input.property.left_grade v)
  · intro v
    let marks := (canonical P (closedLayout R input)).toFieldedInput.rightMarks v
    have read : (marks.map Fin.val).map (encodedMarkGrade R.right_grade) =
        (input.val.marksAt true v.val).map (encodedMarkGrade R.right_grade) :=
      congrArg (List.map (encodedMarkGrade R.right_grade)) (canonical_rightWord P (closedLayout R input) v)
    rw [numericGrade_marks] at read
    exact (congrArg (fun grades => grades.sum % R.rightOrder) read).trans (input.property.right_grade v)

/-- Close the physical roster in the original residue palette. -/
def query (input : Certified R) : ResidueInput R :=
  ⟨(canonical P (closedLayout R input)).toFieldedInput,canonical_legal R input⟩

def canonicalProgram (P : Presentation l r) (valid : NativeRailPlacement → Prop)
    (geometry : ∀ layout, valid layout → FieldedGeometry P layout) :
    Program {layout : NativeRailPlacement // valid layout} (CertifiedFieldedRecord P)
      (BitEncoding.restrict nativeRailPlacementBits valid)
      (BitEncoding.restrict canonicalRecordBits (FieldedRecordValid P)) := by
  let graph := GraphCode.numericToPublicProgram.comp graphProgram
  let raw := graph.fanout ((allMarksProgram false).fanout (allMarksProgram true))
  let output (input : {layout : NativeRailPlacement // valid layout}) :=
    canonical P ⟨input.val,geometry input.val input.property⟩
  exact Program.ofPolytime _ _ output (SymPlGH.Complexity.PolytimeComputable.transport_encoding
    (inputMap := Subtype.val) (function := output) (fun _ => rfl) (fun input => by
      have exactRaw : raw.run input.val =
          (input.val.graph,input.val.allMarks false,input.val.allMarks true) := by
        exact congrArg (fun words => (input.val.graph,words))
          (Prod.ext (allMarksProgram_run input.val false) (allMarksProgram_run input.val true))
      rw [exactRaw]
      rfl) raw.polytime)

/-- The mark rows and graph of the numbered placement are
available at an open contour. -/
def fielded (P : Presentation l r) (input : FieldedLayout P) : FieldedInput P :=
  (canonical P input).toFieldedInput

/-- Print a numbered graph with its literal gathered marks in
polynomial time, including at exposed sites of nonzero current. -/
def fieldedProgram (P : Presentation l r) :
    Program (FieldedLayout P) (FieldedInput P) (fieldedLayoutBits P) (fieldedInputBits P) :=
  (certifiedRecordToFieldedProgram P).comp (canonicalProgram P _ fun _ geometry => geometry)

/-- The fielded program computes the fielded input of a layout. -/
@[simp] theorem fieldedProgram_run (P : Presentation l r) (input : FieldedLayout P) :
    (fieldedProgram P).run input = fielded P input := rfl

/-- The fielded input of a layout has the layout's graph. -/
@[simp] theorem fielded_graph (P : Presentation l r) (input : FieldedLayout P) :
    (fielded P input).graph.val = input.val.graph := rfl

/-- The left mark word of a vertex of the fielded input is the layout's left marks at that vertex. -/
theorem fielded_leftWord (P : Presentation l r) (input : FieldedLayout P)
    (v : Fin input.val.graph.leftVertices) :
    ((fielded P input).leftMarks v).map Fin.val = input.val.marksAt false v.val :=
  canonical_leftWord P input v

/-- The right mark word of a vertex of the fielded input is the layout's right marks at that
    vertex. -/
theorem fielded_rightWord (P : Presentation l r) (input : FieldedLayout P)
    (v : Fin input.val.graph.rightVertices) :
    ((fielded P input).rightMarks v).map Fin.val = input.val.marksAt true v.val :=
  canonical_rightWord P input v

/-- A standard polynomial-time bit program emits the fully legal
base-palette query from the numbered physical roster. -/
def queryProgram : Program (Certified R) (ResidueInput R) (certifiedBits R) (residueInputBits R) :=
  ((certifiedRecordToFieldedProgram P).comp
    (canonicalProgram P (Legal R) fun _ legal => ⟨legal.plane,legal.leftBounds,legal.rightBounds⟩)).certifyOutput
      (canonical_legal R)

/-- The query program computes the query of a certified input. -/
@[simp] theorem queryProgram_run (input : Certified R) : (queryProgram R).run input = query R input := rfl

/-- The rail query has the layout graph. -/
@[simp] theorem query_graph (input : Certified R) : (query R input).val.graph.val = input.val.graph := rfl

/-- The left mark word of a vertex of the query input is the certified layout's left marks at that
    vertex. -/
theorem query_leftWord (input : Certified R) (v : Fin input.val.graph.leftVertices) :
    ((query R input).val.leftMarks v).map Fin.val = input.val.marksAt false v.val :=
  canonical_leftWord P (closedLayout R input) v

/-- The right mark word of a vertex of the query input is the certified layout's right marks at
    that vertex. -/
theorem query_rightWord (input : Certified R) (v : Fin input.val.graph.rightVertices) :
    ((query R input).val.rightMarks v).map Fin.val = input.val.marksAt true v.val :=
  canonical_rightWord P (closedLayout R input) v

end SymPlGH.TwoSorted.NativeRailPlacement
