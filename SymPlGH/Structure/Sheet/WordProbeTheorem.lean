module

public import SymPlGH.Structure.Sheet.WordProbe
public import SymPlGH.Structure.Sheet.ReverseTheorem

/-!
# The ordinary word probe at a lifted edge

Section 40, ordinary mode: at a lifted ordinary edge
with a reduced ordinary presentation, the table `2^{-dist}` of
`exists_wordProbe` lies in the binary graph closure of the edge. The edge
lies in its own closure, and the lift supplies an inhabited shore and
proportional classes of one size, which are the fibres over pairs of a core
label and a word (`leftFibre_card`).
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

/-- **(Lemma 25.3) mode.** -/
theorem ordinaryWordProbe : OrdinaryWordProbe := by
  intro q P G lifted ordinary reduced
  have inhabited : 0 < q := lifted.1
  obtain ⟨distance, zero, member⟩ := exists_wordProbe P G
    (edge_mem_binaryGraphClosure P) ordinary reduced inhabited _
    (leftFibre_card G lifted.2.2.2.1 ⟨0, inhabited⟩)
  exact ⟨2⁻¹, by norm_num, by norm_num, distance, zero, member⟩

/-- Corollary 4.6 and Theorem 25.5: the field `ZeroSheetReverse` from the sorted statement. -/
theorem zeroSheetReverse_of_sorted (sorted : SortedZeroSheetReverse) : ZeroSheetReverse :=
  zeroSheetReverse_of ordinaryWordProbe sorted

end SymPlGH.Assembly
