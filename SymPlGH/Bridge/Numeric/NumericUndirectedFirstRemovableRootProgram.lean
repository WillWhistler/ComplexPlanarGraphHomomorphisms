module

public import SymPlGH.Bridge.Numeric.NumericUndirectedRemovableRootProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed search over all physical vertex frames

One framed vertex entry pays for one candidate ID. The program tests
the complete physical index row against the same endpoint and anchor
rows and returns the first passing numeric ID, or the number of vertex
frames when no ID passes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericUndirectedFirstRemovableRootProgram.N := natBitEncoding
open NumericUndirectedFirstRemovableRootProgram
abbrev NumericUndirectedFirstRemovableRootProgram.B := boolBitEncoding
abbrev NumericUndirectedFirstRemovableRootProgram.Row := listBitEncoding N
abbrev NumericUndirectedFirstRemovableRootProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedFirstRemovableRootProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedFirstRemovableRootProgram.Data := prodBitEncoding Edges Row
abbrev NumericUndirectedFirstRemovableRootProgram.Input := prodBitEncoding Data Row

/-- Physical zero-based indices of an existing framed row. -/
noncomputable def numericFramedIndexRowProgram :
    Program (List ℕ) (List ℕ) Row Row :=
  (mapFramedList (projectFirst N N)).comp
    (enumerateFramedList N)

/-- The framed index program lists the indices of the values. -/
@[simp] theorem numericFramedIndexRowProgram_run
    (values : List ℕ) :
    numericFramedIndexRowProgram.run values =
      List.range values.length := by
  simp [numericFramedIndexRowProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    Function.comp_def, List.map_coe_finRange_eq_range]

/-- Scan every physical vertex frame, and return the first removable
candidate index. If none passes, return `vertices.length`. -/
noncomputable def numericUndirectedFirstRemovableRootProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × List ℕ) ℕ
      Input N := by
  let data : Program _ _ Input Data := projectFirst Data Row
  let vertices : Program _ _ Input Row :=
    (projectSecond Edges Row).comp data
  let indices : Program _ _ Input Row :=
    numericFramedIndexRowProgram.comp vertices
  let client : Program _ _
      (prodBitEncoding Input N) B :=
    numericUndirectedRemovableRootProgram.comp
      (associateRightProduct Data Row N)
  let flags : Program _ _ Input (listBitEncoding B) :=
    (retainedWordRow client).comp
      ((Program.identity Input).fanout indices)
  exact (firstIndexFramedList B).comp
    ((constant Input B true).fanout flags)

/-- The first removable root program finds the first removable vertex. -/
@[simp] theorem numericUndirectedFirstRemovableRootProgram_run
    (edges : List (ℕ × ℕ)) (vertices anchors : List ℕ) :
    numericUndirectedFirstRemovableRootProgram.run
        ((edges, vertices), anchors) =
      ((List.range vertices.length).map fun start =>
        numericUndirectedRemovableRootProgram.run
          ((edges, vertices), (anchors, start))).idxOf true := by
  simp [numericUndirectedFirstRemovableRootProgram]

end SymPlGH.Bridge
