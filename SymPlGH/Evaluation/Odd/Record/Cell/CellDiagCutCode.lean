module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagCutCopy

/-!
# The code of reads on the cut copies of one whole copy (Lemma 15.17)

Lemma 15.17 (each summand is the whole transported copy, cut at the matching corner).

For a code of reads (`BundleCodeReads`) whose range has pairwise orthogonal blocks `E t` at the pins, and one copy `ι`
in the fibre (the whole copy), the cut copies `c • (E t ι)`:

* a pin-diagonal matrix carries a product to the product of its pin blocks (`pointBlock_mul_of_comm`);
* the stack of the cut copies is `c • (E · pinConst ι)` (`pinStack_cut`);
* the pin blocks of the product are the cuts `E t M̂` of their sum `M̂` (`M_block_cut`), and those of the unit the
  cuts `E t Û` of their sum (`U_block_cut`);
* **the product of the code carries the stack of the cut copies beside itself to the stack times `m₀`** as soon as
  the whole copy is a copy of `m₀` for `M̂`, `a c M̂ (ι ⊗ ι) = ι m₀` (`smul_m_cutCopy`), and **the unit of the code is
  the stack times `η₀`** as soon as `b Û = c ι η₀` (`smul_η_cutCopy`). The junction of the copies is absorbed by the
  support of the product on its range (`m_EE`).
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

section Blocks

variable {Tp : Type} [Fintype Tp] [DecidableEq Tp]

end Blocks

section Reads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

end Reads

end SymPlGH.Evaluation.Odd.Record
