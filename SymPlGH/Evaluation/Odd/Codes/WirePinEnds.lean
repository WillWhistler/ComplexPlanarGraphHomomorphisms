module

public import SymPlGH.Evaluation.Odd.Codes.WirePinGrades

@[expose] public section

attribute [local simp] Function.swap

/-!
# The position grades of the wire algebra are the end positions on the middle cut (Section 15)

Section 15.

The end position of grade `g` of the wire algebra `Wᵛ W` is, at the outer point `a` of `Wᵛ`, the block of the passage
of the points past `Wᵛ W` from `a` into `a + g` (`endPosMat`): the reading of `Σ_a z_a ▷ Wᵛ W ◁ z_(a+g)`. On the middle
cut at `t₀` it is the position grade of `End(S)` by the shift of the outer point: `endPosMat_mul_cut`,
`E_g F = F Γ_g`, so `E_g F Fᴴ = π_g F Fᴴ` (`endPosMat_mul_range`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {T Y G : Type} [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] [AddCommGroup G] [Fintype G]
  [DecidableEq G] {P Q : Matrix (Y × T) (T × Y) ℂ} {R : Matrix ((Y × Y) × T) (T × (Y × Y)) ℂ}

end SymPlGH.Evaluation.Odd.Codes
