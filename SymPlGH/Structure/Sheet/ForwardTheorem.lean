module

public import SymPlGH.Structure.Sheet.ForwardSorted
public import SymPlGH.Structure.Fields

/-!
# The forward zero-sheet transfer

Corollary 4.6 and Theorem 25.5: at a lifted edge with a presentation
in its mode, polynomial time for the zero sheet gives polynomial time for
the edge. The reduction is the factorization of the value through the zero sheet into its Ising factors; it uses neither
reduction of the presentation nor any property of the lift beyond a
nonempty left shore.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

/-- Corollary 4.6: the field `ZeroSheetForward`. -/
theorem zeroSheetForward : ZeroSheetForward := by
  intro D G lifted mode _
  cases D with
  | ordinary P =>
      exact hasPolynomialTimeAlgorithm_of_zeroSheet_ordinary P G ⟨0, lifted.1⟩ mode
  | sorted F B =>
      exact hasPolynomialTimeAlgorithm_of_zeroSheet_sorted F B G ⟨0, lifted.1⟩

end SymPlGH.Assembly
