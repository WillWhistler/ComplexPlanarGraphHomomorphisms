module

public import SymPlGH.Paper.Section15StepsStringsCorner

/-! Columns of maps of a wire with the list algebra adjoined. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Paper.Section15Steps.Corner
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)

/-- The operator commutes with the right action of the list algebra. -/
def ListRightLinear (X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) : Prop :=
  ∀ η, X * adjRight F sort P η = adjRight F sort P η * X

/-- Evaluation on the products of the unit with the basis vectors of the wire. -/
def listColumns (F : CodeFamily Bool) {k : ℕ} (sort : Fin k → Bool) (X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) :
    F.Tup sort × (Y × Y) → ℂ :=
  fun t => ∑ i, X (t.1,t.2.1) (i,t.2.2) * F.frameUnit sort i

end SymPlGH.Paper.Section15Steps.Corner

