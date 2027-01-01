module

public import SymPlGH.Problem.Projected.ProjectedDegreeTwoProductFork
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree
public import SymPlGH.Problem.Native.NativeCurriedHostCornerSweep

/-!
# Save the retired root in the selected host interval

The centre leaf is read from its original COPY layout. Every old
fringe and unary placement in that interval keeps its address.
The saved expression contracts the old centre colour with the
original root coefficient vector at that one leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition

private abbrev savedShore (f : ArchivedHostFringe) : Bool := f.2.1

variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ)
  (strips : ℕ → ArchivedHostStrip (K := ℂ) (fun side => hostRegularVector (checkerboardRegularHost H side)))
  (fringe : ArchivedHostFringe → I → ℂ)

local notation "Eval" => fun choice => LayeredHostProduct.value strips ProjectedHostLeaf.shore (projectedHostLeafRead fringe choice)
local notation "Saved" => LayeredHostProduct.value strips savedShore fringe

theorem stripMarks (address : ℕ) (hints : List Unit) (child : ProjectedHostTree) :
    projectedHostMarks (.unary address hints child) = projectedHostMarks child := by
  rw [projectedHostMarks,projectedHostCornerOccurrences_marks,FixedRecordTree.postorder,List.filterMap_append]
  simp only [projectedHostTokenMark,List.filterMap_cons,List.filterMap_nil,List.append_nil]
  exact (projectedHostCornerOccurrences_marks child).symm

namespace ProjectedHostDegreeTwoCut

variable {host : ProjectedHostTree} {a z b : LiveHostProjectorMark} (cut : ProjectedHostDegreeTwoCut host a z b)

end ProjectedHostDegreeTwoCut

end SymPlGH.Record
