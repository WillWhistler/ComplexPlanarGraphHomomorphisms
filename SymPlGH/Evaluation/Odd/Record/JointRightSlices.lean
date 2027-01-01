module

public import SymPlGH.Evaluation.Odd.Record.JointRightOfLeft

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right joint weight from the slices of the action and the carried fibres

The joint traces of a comparison code are read on its slices `Σ_k Q_k (S_(kh) ⊗ 1)` against the joint head block
`F`, and on its carried fibres `Σ_k (1 ⊗ conj S_(kh) ⊗ 1) Q_kᴴ` against the carried head block `F'`. After one
unitary change `U` of the pair word, in which the middle is `Σ c E (X ⊗ Xᵀ)`, the slices pass to `S' ⊗ 1`, the head
block to `D ⊗ 1` and the carried head block to `1 ⊗ Dᵀ`, the two traces are the premises of `right_of_leg_data`
(`right_of_slices`). At the first fused letter `U = 1`; at the second it is the unitary of the pair.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData
open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y J Z K : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype Z] [Fintype K] [DecidableEq K]

omit [Fintype J] [Fintype Z] [Fintype K] [DecidableEq K] in
/-- Conjugation by a unitary keeps the trace. -/
theorem trace_unitary_conj {W : Type} [Fintype W] [DecidableEq W] (U M : Matrix W W ℂ) (hU : Uᴴ * U = 1) :
    (U * M * Uᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [Fintype J] [Fintype Z] [Fintype K] [DecidableEq K] in
/-- Conjugation by a unitary is multiplicative. -/
theorem unitary_conj_mul {W : Type} [Fintype W] [DecidableEq W] (U M N : Matrix W W ℂ) (hU : Uᴴ * U = 1) :
    U * M * Uᴴ * (U * N * Uᴴ) = U * (M * N) * Uᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

omit [Fintype J] [Fintype Z] [Fintype K] [DecidableEq K] in
/-- Conjugation by a matrix is additive. -/
theorem unitary_conj_sum {W ι : Type} [Fintype W] [Fintype ι] (U : Matrix W W ℂ) (M : ι → Matrix W W ℂ) :
    U * (∑ i, M i) * Uᴴ = ∑ i, U * M i * Uᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- **The right joint weight is idempotent from the left one, read on the slices and the carried fibres**: after a
unitary change `U` of the pair word in which the middle is `Σ c E (X ⊗ Xᵀ)`, the slices are `S' ⊗ 1`, the head
block is `D ⊗ 1` and the carried head block is `1 ⊗ Dᵀ`, the left joint traces `b conj(W^L)` and the carried joint
traces `b W^R` give the premises of `right_of_leg_data`. -/
theorem right_of_slices (U : Matrix (Y × (Y × Unit)) (Y × (Y × Unit)) ℂ) (hU : Uᴴ * U = 1)
    (p p' : Matrix (Y × J) (J × Y) ℂ) (r : Matrix (Y × Z) (Z × Y) ℂ)
    (f g : Matrix J Z ℂ) (nf : MatrixPassNatural p' r fᴴ) (ng : MatrixPassNatural p' r gᴴ)
    (Qm : J → Matrix (Y × (Y × Unit)) (Y × (Y × Unit)) ℂ) (HD HC : Matrix (Y × (Y × Unit)) (Y × (Y × Unit)) ℂ)
    (D : Matrix Y Y ℂ) (hD : Dᴴ = D) (hHD : U * HD * Uᴴ = leftLetter D) (hHC : U * HC * Uᴴ = mateLetter D)
    (hSl : ∀ k h, U * (codeBlock p k h ⊗ₖ (1 : Matrix (Y × Unit) (Y × Unit) ℂ)) * Uᴴ =
      leftLetter (codeBlock p' k h))
    (hSc : ∀ k h, U * ((1 : Matrix Y Y ℂ) ⊗ₖ ((codeBlock p k h).map Star.star ⊗ₖ (1 : Matrix Unit Unit ℂ))) * Uᴴ =
      (mateLetter (codeBlock p' k h))ᴴ)
    (X : K → Matrix Y Y ℂ) (η : K → ℂ) (t c : ℂ)
    (hX : ∀ a, (X a).trace = t * Star.star (η a)) (hc : ∀ a, X a * D = D * X a)
    (E : Matrix (K × K) J ℂ) (V : Matrix K Z ℂ)
    (h1 : (unitInSecond η)ᴴ * E = V * fᴴ) (h2 : (unitInFirst η)ᴴ * E = V * gᴴ)
    (hQ : ∀ k, U * Qm k * Uᴴ = ∑ a : K × K, (c * E a k) • (X a.1 ⊗ₖ padLetter (X a.2)ᵀ))
    (WL WR : J → ℂ) (b : ℂ) (hb : b ≠ 0) (hb' : Star.star b = b)
    (hjS : ∀ h, ((∑ k, Qm k * (codeBlock p k h ⊗ₖ (1 : Matrix (Y × Unit) (Y × Unit) ℂ))) * HD).trace =
      b * Star.star (WL h))
    (hjC : ∀ h, (HC * ∑ k, ((1 : Matrix Y Y ℂ) ⊗ₖ ((codeBlock p k h).map Star.star ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (Qm k)ᴴ).trace = b * WR h)
    (m : Matrix J (J × J) ℂ) (n : Matrix Z (Z × Z) ℂ)
    (T₀ : Matrix J J ℂ) (hT : T₀ * f = g)
    (mf : m * (f ⊗ₖ f) = f * n) (mg : m * (g ⊗ₖ g) = g * n)
    (hl : ∀ j, ∑ a, ∑ a', m j (a,a') * WL a * WL a' = WL j) :
    ∀ j, ∑ a, ∑ a', m j (a,a') * WR a * WR a' = WR j := by
  refine right_of_leg_data p' r f g nf ng D hD X η t c hX hc E V h1 h2 (fun k => U * Qm k * Uᴴ) hQ WL WR b hb hb'
    ?_ ?_ m n T₀ hT mf mg hl
  · intro j
    have e : (∑ k, U * Qm k * Uᴴ * leftLetter (codeBlock p' k j)) * leftLetter D =
        U * ((∑ k, Qm k * (codeBlock p k j ⊗ₖ (1 : Matrix (Y × Unit) (Y × Unit) ℂ))) * HD) * Uᴴ := by
      rw [← hHD, ← unitary_conj_mul U _ _ hU, unitary_conj_sum]
      refine congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hSl k j, unitary_conj_mul U _ _ hU]
    rw [e, trace_unitary_conj U _ hU]
    exact hjS j
  · intro j
    have hq : ∀ k, (U * Qm k * Uᴴ)ᴴ = U * (Qm k)ᴴ * Uᴴ := fun k => by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e : mateLetter D * (∑ k, U * Qm k * Uᴴ * mateLetter (codeBlock p' k j))ᴴ =
        U * (HC * ∑ k, ((1 : Matrix Y Y ℂ) ⊗ₖ ((codeBlock p k j).map Star.star ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (Qm k)ᴴ) * Uᴴ := by
      rw [← hHC, ← unitary_conj_mul U _ _ hU, unitary_conj_sum, Matrix.conjTranspose_sum]
      refine congrArg (HMul.hMul _) ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_mul, ← hSc k j, hq k, unitary_conj_mul U _ _ hU]
    rw [e, trace_unitary_conj U _ hU]
    exact hjC j

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
