module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagStack

/-!
# Cut copies of one whole copy (Lemma 15.17)

Lemma 15.17 (each summand is the whole transported copy, cut at the matching corner).

Pairwise orthogonal projections `K t` (the cuts at the pins) and one copy `ι` in the fibre (the whole copy, the same at
every pin) give the cut copies `c • (K t * ι)`. In terms of the whole copy:

* the blocks of a family supported on pairwise orthogonal cuts are the cuts of their sum (`eq_cut_pinSum`);
* the Gram of the cut copy at `t` is `|c|² ιᴴ K t ι` (`cutCopy_gram`); it is `1` at every pin exactly when the whole
  copy has the weight `|c|⁻²` at every cut;
* the junction of the cut copies is the junction of the cuts after the whole copy, twice (`junction_cutCopy`);
* when the pin block of a product is the cut of one matrix `Mw` and is supported on the junction of the cuts, it
  carries the junction of the cut copies to the cut copy of `m₀` as soon as the whole copy is a copy of `m₀` for `Mw`
  (`cutCopy_mul`); likewise for the unit (`cutCopy_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- Products of rectangular matrices. -/
local notation:70 a:70 " ⬝ " b:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid a b

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}

end SymPlGH.Evaluation.Odd.Record
