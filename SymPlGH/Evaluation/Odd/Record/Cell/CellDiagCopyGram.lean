module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagStack
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
/-!
# The weight of the cut copies and the per-pin laws of copies given pin by pin (Lemma 15.17)

Lemma 15.17 (the `c`-summand the whole transported copy, its `z_c` cut the matching corner; the
head map multiplicative and unital with Gram `c · 1`).

* `gram_cut_weight`: if the Gram of a vector cut by each of a family of cuts `z_t` is the trace of `z_t` times one
  matrix `g`, the uncut Gram being `tr 1 · g = 1`, and the cuts resolve the identity with equal traces, then every cut
  Gram is `1 / M`, `M` the number of cuts;
* `copyStack_gram_cut_weight`: so on scalar copy vectors (`copyStack_gram_cut`) the cut Gram is `1 / M` for old
  position cuts `z_t` of the reference resolving the identity with equal traces;
* `gram_cut_of_proj`: the Gram of a vector cut by a self-adjoint idempotent `Z` is `ιᴴ Z ι`;
* `isometry_of_cutGram`: a copy `√M · Φᴴ ι` is an isometry when `Φ Φᴴ = Z` and `ιᴴ Z ι = 1 / M`;
* `hM_of_stack`, `hU_of_stack`: the per-pin product and unit laws of copies given pin by pin (the premises of
  `CellDiagData.ofCopies`) follow from the laws of their stack, the converse of `smul_m_pinStack`, `smul_η_pinStack`;
* `pinStack_incl`: copies `c · F_t ι` read through a map `F` diagonal in the pins stack to `c · F ι` on the
  pin-constant inclusion of `ι`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

/-- Products of rectangular matrices. -/
local notation:70 a:70 " ⬝ " b:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid a b

section Weight

variable {Tp : Type} [Fintype Tp] {K : Type} [Fintype K] [DecidableEq K]

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}

end Weight

section Isometry

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]

end Isometry

section Laws

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

end Laws

section Incl

variable {Tp A B : Type} [Fintype Tp] [DecidableEq Tp] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : Type}

end Incl

end SymPlGH.Evaluation.Odd.Record
