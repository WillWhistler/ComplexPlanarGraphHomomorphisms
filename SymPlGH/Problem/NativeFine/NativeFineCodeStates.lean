module

public import SymPlGH.Core.UniformSplitAtomChart
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost

/-!
# The unit and marked atom on the same fine code

The original cup is the sum of the atom columns. The original
vacuum tensor is the column of its occupied atom. In both cases
the original graph supplies the exact scaled state in the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ}

local notation "emb" => P.field.complexEmbedding
local notation "word" => neutralChannelWord side

/-- The ordinary cup is the sum of the uniform atom columns,
with their common normalization restored. -/
theorem normalizedFineCodeCup_read (D : SplitExpectationModel I E) (root : Fin D.blockCount) :
    coordinateCupColumn = D.atomColumnLength root •
      (D.uniformAtomChart root * (Matrix.of fun (_ : Fin D.blockCount) (_ : Unit) => (1 : ℂ))) := by
  let α := D.atomColumnLength root
  have live := D.atomColumnLength_ne_zero root
  ext p t
  cases t
  have all := congrArg (fun M : Matrix I I ℂ => M p.1 p.2) D.codeAtom_sum
  have summation : (∑ a, D.codeAtom a p.1 p.2) = coordinateCupColumn p () := by
    simpa only [Matrix.sum_apply,coordinateCupColumn,Matrix.of_apply,Matrix.one_apply] using all
  change coordinateCupColumn p () = α * (∑ a, (α⁻¹ * D.codeAtom a p.1 p.2) * 1)
  rw [← summation]
  simp only [mul_one,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ live,one_mul,α]

namespace ResiduePalette

end ResiduePalette

end SymPlGH.TwoSorted
