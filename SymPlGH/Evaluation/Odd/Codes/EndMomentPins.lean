module

public import SymPlGH.Evaluation.Odd.Codes.EndMomentChannel

/-!
# The pin reading of the closure of the passed centre (Section 15)

Lemma 15.17 (the closure of the passed centre; frame coordinates for the trace).

A row block `R` that absorbs `Q ⊗ 1` on its input, with `Q L_s = [s = o] Q`, sees only the term `L_o ⊗ D_o` of a pin
sum `Σ_s L_s ⊗ D_s` (`EndMoment.strip_end`); a block absorbing a pin resolution `Σ_s C_s ⊗ Q_s` sees `Σ_s C_s ⊗ Q_s X`
as `1 ⊗ X` (`EndMoment.strip_middle`). The sandwich `A (1 ⊗ X) Aᴴ` is the channel of the raw columns of `A`
(`EndMoment.sandwich_columns`); compressing the columns by `E` with `E Eᴴ` fixing them leaves the channel unchanged
(`EndMoment.compress_channel`). Together: if each pin block `A_t` absorbs the pin resolution and its sandwich of the
cut input is `Q_t Y`, the channel of the compressed columns carries `X` to `Y` (`EndMoment.channel_of_read_cut`).
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Codes.EndMoment
open Matrix
open scoped Kronecker
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V B H P Z : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P] [Fintype Z]

/-- When `A` absorbs `∑ C t ⊗ Q t`, the projections `Q t` may be stripped from the middle. -/
theorem strip_middle (A : Matrix V (B × V) ℂ) (C : P → Matrix B B ℂ) (Q : P → Matrix V V ℂ)
    (hs : A * (∑ t, C t ⊗ₖ Q t) = A)
    (X : Matrix V H ℂ) :
    A * (∑ t, C t ⊗ₖ (Q t * X)) = A * ((1 : Matrix B B ℂ) ⊗ₖ X) := by
  conv_rhs => lhs; rw [← hs]
  rw [Matrix.mul_assoc, Matrix.sum_mul]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The square block of a matrix at a fixed middle index `b`. -/
def rawCol (A : Matrix V (B × V) ℂ) (b : B) : Matrix V V ℂ := Matrix.of fun x y => A x (b,y)

/-- Sandwiching `1 ⊗ X` by `A` is the channel of the raw columns of `A`. -/
theorem sandwich_columns (A : Matrix V (B × V) ℂ) (X : Matrix V V ℂ) :
    A * ((1 : Matrix B B ℂ) ⊗ₖ X) * Aᴴ = channel (rawCol A) X := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    channel, Matrix.sum_apply, rawCol, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp

/-- The channel is unchanged by recombining the Kraus operators through a coisometric `E`. -/
theorem compress_channel (A : B → Matrix V V ℂ) (E : Matrix B Z ℂ)
    (hs : ∀ i, ∑ j, (E * Eᴴ) j i • A j = A i) (X : Matrix V V ℂ) :
    channel (fun z => ∑ i, E i z • A i) X = channel A X := by
  have h (i : B) : ∑ z, star (E i z) • ∑ j, E j z • A j = A i := by
    rw [← hs i]
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  unfold channel
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  simp only [Finset.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Matrix.smul_mul, ← Finset.sum_mul, h]

/-- The channel of the closure of the passed centre, computed from its reading through the pin cut. -/
theorem channel_of_read_cut (A : P → Matrix V (B × V) ℂ) (E : Matrix (P × B) Z ℂ)
    (Q : P → Matrix V V ℂ) (C : P → P → Matrix B B ℂ)
    (ha : ∀ t, A t * (∑ s, C s t ⊗ₖ Q s) = A t)
    (hs : ∀ i, ∑ j : P × B, (E * Eᴴ) j i • rawCol (A j.1) j.2 = rawCol (A i.1) i.2)
    (hq : ∑ t, Q t = 1) (X Y : Matrix V V ℂ)
    (hr : ∀ t, A t * (∑ s, C s t ⊗ₖ (Q s * X)) * (A t)ᴴ = Q t * Y) :
    channel (fun z => ∑ j : P × B, E j z • rawCol (A j.1) j.2) X = Y := by
  rw [compress_channel (fun j : P × B => rawCol (A j.1) j.2) E hs, channel,
    Fintype.sum_prod_type]
  calc _ = ∑ t, Q t * Y := by
         refine Finset.sum_congr rfl fun t _ => ?_
         rw [← hr t, strip_middle _ _ _ (ha t), sandwich_columns]
         rfl
       _ = _ := by rw [← Finset.sum_mul, hq, Matrix.one_mul]

end
end SymPlGH.Evaluation.Odd.Codes.EndMoment
