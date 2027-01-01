module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentCompactSemantics
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid canonical root-index extraction

The physical canonical-label row has one binary entry per declared
vertex. An indexed scan selects the positions whose labels equal
their indices. These are precisely the component roots once the row
has passed through the checked n²-sweep program.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- On any physical label row, retain its fixed-point positions. -/
def fixedRootIndices (labels : List ℕ) : List ℕ :=
  ((labels.mapIdx fun index label => (index, label)).filter
    (fun item => decide (item.1 = item.2))).map Prod.fst

/-- The standard TM2 root-index extractor. Each index is generated
from a physically present label frame. -/
noncomputable def fixedRootIndicesProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList (projectFirst natBitEncoding natBitEncoding)).comp
    ((filterFramedList equal).comp
      (enumerateFramedList natBitEncoding))

/-- `fixedRootIndicesProgram` computes `fixedRootIndices`. -/
@[simp] theorem fixedRootIndicesProgram_run (labels : List ℕ) :
    fixedRootIndicesProgram.run labels = fixedRootIndices labels := by
  simp only [fixedRootIndicesProgram, Program.comp_run,
    mapFramedList_run, filterFramedList_run,
    enumerateFramedList_run]
  have heq : equal.run =
      (fun item : ℕ × ℕ => decide (item.1 = item.2)) := by
    funext item
    exact equal_run item.1 item.2
  rw [heq]
  rfl

/-- The complete checked input pays for its label row and the root
scan; the only branch test is natural-number equality. -/
noncomputable def checkedFixedRootIndicesProgram :
    Program Code (List ℕ) bitEncoding
      (listBitEncoding natBitEncoding) :=
  fixedRootIndicesProgram.comp repeatedComponentLabelsProgram

/-- `checkedFixedRootIndicesProgram` computes `fixedRootIndices`. -/
@[simp] theorem checkedFixedRootIndicesProgram_run (code : Code) :
    checkedFixedRootIndicesProgram.run code =
      fixedRootIndices (rawRepeatedComponentLabels code.val) := by
  simp [checkedFixedRootIndicesProgram]

/-- Fixed positions in the canonical physical label row are exactly
the semantic active component roots, in original vertex order. -/
theorem fixedRootIndices_componentRoots {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    fixedRootIndices
        (List.ofFn (fun vertex : Fin n =>
          (edgeComponentRoot edges vertex).val)) =
      (fixedComponentRoots edges).map Fin.val := by
  simp only [fixedRootIndices, fixedComponentRoots,
    List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn]
  have hpair :
      List.ofFn (fun i : Fin n =>
        (i.val, (edgeComponentRoot edges i).val)) =
      (List.ofFn (fun i : Fin n => i)).map
        (fun i => (i.val, (edgeComponentRoot edges i).val)) := by
    rw [List.map_ofFn]
    rfl
  simp only [Fin.cast] at *
  rw [hpair]
  simp only [List.filter_map, List.map_map, Fin.ext_iff]
  change (List.filter
      (fun vertex : Fin n =>
        decide (vertex.val = (edgeComponentRoot edges vertex).val))
      (List.ofFn (fun vertex : Fin n => vertex))).map Fin.val =
    (List.filter
      (fun vertex : Fin n =>
        decide ((edgeComponentRoot edges vertex).val = vertex.val))
      (List.ofFn (fun vertex : Fin n => vertex))).map Fin.val
  have hp : (fun vertex : Fin n =>
      decide (vertex.val = (edgeComponentRoot edges vertex).val)) =
      (fun vertex : Fin n =>
        decide ((edgeComponentRoot edges vertex).val = vertex.val)) := by
    funext vertex
    simp [eq_comm]
  rw [hp]

end SymPlGH.Problem.GraphMatrix
