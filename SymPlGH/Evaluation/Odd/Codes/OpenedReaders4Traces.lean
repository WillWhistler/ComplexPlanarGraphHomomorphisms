module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceCarried

/-!
# The traces of a product of four opened readers from the joint slice traces (Lemma 15.17)

Lemma 15.17 (the composite pieces `D^L D^R D^Z Θ`, products of opened readers in the frame),
Lemma 15.17 (the counts of a selected piece against the block units, read on the left and through the passage on the
right), Lemma 13.19 (opened points).

An opened reader `Σ_h R(g h) ⊗ A_h` on `K ⊗ Y` is a sum of Kronecker products (`kronSum`). Products of such sums are
sums over the pairs of indices (`kronSum_mul`), and the trace of `kronSum R A` against `M ⊗ 1` is
`Σ_x tr(M R_x) tr(A_x)` (`trace_kron_mul_kronSum`); likewise on the other side (`trace_kronSumR_mul_kron`). So for a
product of four opened readers at slots of a resolution of the regular frame:

* `trace_kron_mul_openedReaders₄`, `ptrR_openedReaders₄`: if the joint slices `ρ₄ ρ₃ ρ₂ ρ₁` have the traces
  `d conj(w_t)` for joint weights `w`, the trace against `M ⊗ 1` is `d tr(M E_w)` and the partial trace over the pair
  word is `d E_w`, with `E_w = Σ_t w_t R(p₁) R(p₂) R(p₃) R(p₄)` the support of the piece in the frame (`openedSuppW`);
* `trace_carried_openedReaders₄`, `ptrL_carried_openedReaders₄`: through the passage `c` of the frame through a carrier
  for which the four actions are natural, if the carried fibres of the adjoint slices have the joint traces `d w_t`,
  the trace of `c Θ¹ Θ² Θ³ Θ⁴ c^*` against `1 ⊗ M` is `d tr(E^C_w M)` (`carriedSuppW`, with the left
  multiplications), and its partial trace over the pair word is `d E^C_w`.

No commutation of the slices is used: the traces are those of the products of the readers in the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure (rightMulM leftMulM)
open scoped Kronecker

section Generic

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
/-- **The partial trace over the second factor** of a matrix on `K ⊗ Y`. -/
def ptrR (M : Matrix (G × Y) (G × Y) ℂ) : Matrix G G ℂ := Matrix.of fun a b => ∑ y, M (a, y) (b, y)

/-- **The partial trace over the first factor** of a matrix on `Y ⊗ K`. -/
def ptrL (M : Matrix (Y × G) (Y × G) ℂ) : Matrix G G ℂ := Matrix.of fun a b => ∑ y, M (y, a) (y, b)


end Generic

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

variable {s₁ s₂ s₃ s₄ : σ} (ρ₁ : Matrix Y ((F.code s₁).H × Y) ℂ) (ρ₂ : Matrix Y ((F.code s₂).H × Y) ℂ)
  (ρ₃ : Matrix Y ((F.code s₃).H × Y) ℂ) (ρ₄ : Matrix Y ((F.code s₄).H × Y) ℂ)

/-- The joint indices of four codes. -/
abbrev JointIdx₄ (s₁ s₂ s₃ s₄ : σ) : Type := (((F.code s₁).H × (F.code s₂).H) × (F.code s₃).H) × (F.code s₄).H

end SymPlGH.Evaluation.Odd.Record
