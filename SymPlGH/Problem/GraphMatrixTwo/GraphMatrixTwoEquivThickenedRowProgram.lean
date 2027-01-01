module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivRootClasses
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivClassAssignments
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivEncodedSource
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid copied root labels

The component-root row of an equality graph word is physically
framed. For fixed positive exponent `t+1`, a retained-word client
copies each root label `t+1` times. The output row has exactly
`n(t+1)` entries and is a standard-TM2 polynomial-time program.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivThickenedRowProgram.N := natBitEncoding
open GraphMatrixTwoEquivThickenedRowProgram
abbrev GraphMatrixTwoEquivThickenedRowProgram.L := listBitEncoding N

/-- One root label becomes `t+1` consecutive copies. The fixed
unit-marker list pays for each output copy. -/
noncomputable def replicateRootLabelProgram (t : ℕ) :
    Program ℕ (List ℕ) N L :=
  (retainedWordRow
    (projectFirst N unitBitEncoding)).comp
      ((Program.identity N).fanout
        (constant N (listBitEncoding unitBitEncoding)
          (List.replicate (t + 1) ())))

/-- The replicate root label program returns `t + 1` copies of `root`. -/
@[simp] theorem replicateRootLabelProgram_run
    (t root : ℕ) :
    (replicateRootLabelProgram t).run root =
      List.replicate (t + 1) root := by
  simp [replicateRootLabelProgram]

/-- Copy every framed root value a fixed positive number of times,
in source-variable-major order. -/
noncomputable def repeatedRootLabelsProgram (t : ℕ) :
    Program (List ℕ) (List ℕ) L L :=
  (flattenFramedList N).comp
    (mapFramedList (replicateRootLabelProgram t))

/-- The repeated root labels program replaces each root by `t + 1` copies of it and concatenates
    the results. -/
@[simp] theorem repeatedRootLabelsProgram_run
    (t : ℕ) (roots : List ℕ) :
    (repeatedRootLabelsProgram t).run roots =
      (roots.map fun root =>
        List.replicate (t + 1) root).flatten := by
  change (roots.map (replicateRootLabelProgram t).run).flatten = _
  congr 1
  apply List.map_congr_left
  intro root _
  exact replicateRootLabelProgram_run t root

/-- Copying each root label `t + 1` times multiplies the length by `t + 1`. -/
theorem repeatedRootLabelsProgram_length
    (t : ℕ) (roots : List ℕ) :
    ((repeatedRootLabelsProgram t).run roots).length =
      roots.length * (t + 1) := by
  rw [repeatedRootLabelsProgram_run, List.length_flatten]
  induction roots with
  | nil => simp
  | cons root rest ih =>
      simp only [List.map_map] at ih
      simp [List.map_map, ih, Nat.add_mul, Nat.add_comm]

/-- Zero-based copied-variable positions paired with their root
labels. These positions directly index the repeated physical row. -/
noncomputable def indexedRepeatedRootsProgram (t : ℕ) :
    Program (List ℕ) (List (ℕ × ℕ)) L
      (listBitEncoding (prodBitEncoding N N)) :=
  (enumerateFramedList N).comp (repeatedRootLabelsProgram t)

/-- The indexed repeated roots program pairs each entry of the repeated root label list with its
    position. -/
@[simp] theorem indexedRepeatedRootsProgram_run
    (t : ℕ) (roots : List ℕ) :
    (indexedRepeatedRootsProgram t).run roots =
      ((repeatedRootLabelsProgram t).run roots).mapIdx
        (fun index root => (index, root)) := by
  simp [indexedRepeatedRootsProgram]

end SymPlGH.Problem.GraphMatrix
