module

public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

attribute [local simp] Function.swap

/-!
# The replacement on the range and the trace test for the centre selector

See Lemma 15.17.

`SelectorSupport.of_gram`: a lift `F` of the slices satisfies `A F = B` exactly when `H F = K` and
`tr(B† B) = tr(K† F)` for the Gram `H = A† A` and the mixed traces `K = A† B` (the trace test of (1A)); with
`bent_cup`, `fixes_block`, `gram_zero` and the replacement of right by left multiplication on the range.
-/

noncomputable section
set_option autoImplicit false
open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker ComplexOrder
namespace SymPlGH.Evaluation.Odd.Record.SelectorSupport
variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V]

/-- An identity of matrices tested through the unit. -/
theorem via_unit (R : (V → ℂ) → Matrix V V ℂ) (u : V → ℂ)
    (hu : ∀ x, R x *ᵥ u = x)
    (G L P : Matrix V V ℂ) (hg : G *ᵥ u = L *ᵥ u)
    (hp : P * G = G * P) (hl : P * L = L * P)
    (hc : ∀ x, G * P * R x = R x * (G * P))
    (hpl : ∀ x, L * P * R x = R x * (L * P)) :
    G * P = L * P := by
  have h : (G * P) *ᵥ u = (L * P) *ᵥ u := by
    rw [← hp, ← hl, ← mulVec_mulVec, ← mulVec_mulVec, hg]
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : V → ℂ := Pi.single i 1
  change (G * P) *ᵥ x = (L * P) *ᵥ x
  calc
    _ = (G * P * R x) *ᵥ u := by rw [← mulVec_mulVec _ (G * P) (R x), hu]
    _ = (L * P * R x) *ᵥ u := by rw [hc, hpl, ← mulVec_mulVec _ (R x) (G * P), h, mulVec_mulVec]
    _ = _ := by rw [← mulVec_mulVec, hu]

variable [DecidableEq Y]

/-- For a self-adjoint idempotent `D`, if `G` and `L` agree on the open partial trace of `D`, then
    `G ⊗ 1` and `L ⊗ 1` agree on `D`. -/
theorem on_range (D : Matrix (V × Y) (V × Y) ℂ) (hD : Dᴴ = D) (hd : D * D = D)
    (G L : Matrix V V ℂ) (h : G * ptrOpen D = L * ptrOpen D) :
    (G ⊗ₖ (1 : Matrix Y Y ℂ)) * D = (L ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have hz : (G - L) * ptrOpen D = 0 := by rw [Matrix.sub_mul, h, sub_self]
  have ha : ((G - L) ⊗ₖ (1 : Matrix Y Y ℂ)) * D = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, hD, ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, hd,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      trace_kron_one_mul_eq_ptrOpen, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.trace_zero]
  apply sub_eq_zero.mp
  have hs : ((G - L) ⊗ₖ (1 : Matrix Y Y ℂ)) = (G ⊗ₖ (1 : Matrix Y Y ℂ)) - (L ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    ext
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  rw [← Matrix.sub_mul, ← hs]
  exact ha

end SymPlGH.Evaluation.Odd.Record.SelectorSupport
