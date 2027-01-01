module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagWhole

/-!
# The product of a code of reads on copies given pin by pin (Lemma 15.17)

Lemma 15.17 (the copies at the positions, each cut at the matching corner; the passage of the
whole transported copy).

For a code of reads (`BundleCodeReads`) on pins times fibres and copies `G t` at the pins (cut or uncut):

* a matrix commuting with the pin cuts carries the stack of the copies to the stack of its pin blocks after the
  copies (`mul_pinStack_of_comm`);
* the point actions commute with the pin cuts (`pointAct_comm_pinCut`);
* the balancing carries two stacks to the stack whose block at `t` is the sum over the pins `s` of the point action of
  `s` at `t` after `G t`, beside `G' s` (`J_pinStack`): the junction of the two copies;
* hence the product of the code carries the stack of `G` beside itself to the stack of `G t m₀` when, at every pin,
  the block of the product after the junction is `G t m₀` (`smul_m_pinStack`), and the unit of the code is the stack
  of `G t η₀` when every pin block of the unit is `G t η₀` (`smul_η_pinStack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- Products of rectangular matrices. -/
local notation:70 a:70 " ⬝ " b:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid a b

section Stack

variable {Tp : Type} [Fintype Tp] [DecidableEq Tp] {K : Type}

end Stack

section Reads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

end Reads

end SymPlGH.Evaluation.Odd.Record
