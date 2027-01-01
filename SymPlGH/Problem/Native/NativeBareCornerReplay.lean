module

public import SymPlGH.Problem.Native.NativeSignedHostStripRead

/-!
# Bring the trailing bare corner across a paid fringe

The inverse passage of the fringe's old word moves an opposite
corner. A corner on the same shore commutes with the diagonal
regular factor. Both identities keep all old coordinates open.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringePlacement

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker BigOperators

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- The regular vector is the linear combination of the drawn
shore's original corner projectors. -/
theorem regularVector_sum (H : Matrix I I ℂ) (side : Bool) (v : I → ℂ) :
    hostRegularVector (checkerboardRegularHost H side) v = ∑ i, v i •
      (if side then checkerboardColumnProjection H i else checkerboardRowProjection i) := by
  ext a b
  cases side <;>
    simp only [hostRegularVector,Matrix.of_apply,Matrix.mulVec,dotProduct,checkerboardRegularHost,
      Bool.false_eq_true,ite_false,ite_true,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] <;>
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {U : Type} [Nonempty I] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {A : NativeMarkedSourcePacket sources one one u currents X}
  {L : CheckerboardEncoderControl R false lc embed} {V : CheckerboardEncoderControl R true rc embed}

local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "Id" => (1 : Matrix I I ℂ)

def cornerChart (first last : I → Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun out colours => (first colours.1 * last colours.2) out.1 out.2

end SymPlGH.TwoSorted.NativeFringePlacement
