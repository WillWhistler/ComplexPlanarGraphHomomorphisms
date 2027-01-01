module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedWordIso

/-!
# The right actions read through the compressed passage of the pins (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

For an isometry `pin` of the labels of the points of positive rank into the coordinates of the pin word, intertwining
the passages `Πa` of the frame through the word `(pins ⊗ T) ⊗ W` and `Πq` through `(Q ⊗ T) ⊗ W`, and a self-adjoint
idempotent `D` commuting with `Πq`, the compression `Vw = (pin ⊗ 1) D`:

* `compressPass_eq`: the passage compressed by `Vw ⊗ 1` is `Πq` followed by `1 ⊗ (D ⊗ 1)`;
* `compressPass_rightThrough_comm`: a map supported on `D` commuting with the right actions through `Πq` commutes with
  the right actions through the compressed passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix
open scoped Kronecker

section PinCompress

variable {T Wa Z Tt Yw : Type} [Fintype T] [DecidableEq T] [Fintype Wa] [DecidableEq Wa] [Fintype Z]
  [DecidableEq Z] [Fintype Tt] [DecidableEq Tt] [Fintype Yw] [DecidableEq Yw]
  (Pia : Matrix (((Wa × Tt) × Yw) × T) (T × ((Wa × Tt) × Yw)) ℂ)
  (Piq : Matrix (((Z × Tt) × Yw) × T) (T × ((Z × Tt) × Yw)) ℂ)
  (pin : Matrix Wa Z ℂ) (D : Matrix (Z × Tt) (Z × Tt) ℂ)

/-- **The passage through the compressed word**: with `pin` an isometry intertwining the passages and `D` a
self-adjoint idempotent commuting with `Πq`, `((Vw ⊗ 1)ᴴ ⊗ 1) Pia (1 ⊗ (Vw ⊗ 1)) = Piq (1 ⊗ (D ⊗ 1))` for
`Vw = (pin ⊗ 1) D`. -/
theorem compressPass_eq (k1 : Pia * ((1 : Matrix T T ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) ⊗ₖ (1 : Matrix Yw Yw ℂ))) =
      (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) ⊗ₖ (1 : Matrix Yw Yw ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Piq)
    (k2 : Piq * ((1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ))) =
      ((D ⊗ₖ (1 : Matrix Yw Yw ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Piq)
    (hpiso : pinᴴ * pin = 1) (hDs : Dᴴ = D) (hDD : D * D = D) :
    ((((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))ᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        Pia *
        ((1 : Matrix T T ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))) =
      Piq *
        ((1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ))) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = (pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) ⊗ₖ (1 : Matrix Yw Yw ℂ) := ⟨_, rfl⟩
  obtain ⟨Dw, hDwdef⟩ : ∃ Dw, Dw = D ⊗ₖ (1 : Matrix Yw Yw ℂ) := ⟨_, rfl⟩
  rw [← hMdef] at k1
  rw [← hDwdef] at k2
  have hV : ((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ) = M * Dw := by
    rw [hMdef, hDwdef, ← mul_kronecker_mul, Matrix.one_mul]
  have hMiso : Mᴴ * M = 1 := by
    rw [hMdef]
    simp only [conjTranspose_kronecker, conjTranspose_one]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hpiso, Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_kronecker_one]
  have hDws : Dwᴴ = Dw := by rw [hDwdef, conjTranspose_kronecker, conjTranspose_one, hDs]
  have hDwD : Dw * Dw = Dw := by rw [hDwdef, ← mul_kronecker_mul, hDD, Matrix.one_mul]
  have e1 : ((M * Dw)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) =
      (Dw ⊗ₖ (1 : Matrix T T ℂ)) * (Mᴴ ⊗ₖ (1 : Matrix T T ℂ)) := by
    rw [conjTranspose_mul, hDws, ← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (1 : Matrix T T ℂ) ⊗ₖ (M * Dw) =
      ((1 : Matrix T T ℂ) ⊗ₖ M) * ((1 : Matrix T T ℂ) ⊗ₖ Dw) := by
    rw [← mul_kronecker_mul (1 : Matrix T T ℂ) (1 : Matrix T T ℂ) M Dw, Matrix.one_mul]
  have e3 : (Mᴴ ⊗ₖ (1 : Matrix T T ℂ)) * (M ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hMiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have e4 : ((1 : Matrix T T ℂ) ⊗ₖ Dw) * ((1 : Matrix T T ℂ) ⊗ₖ Dw) =
      (1 : Matrix T T ℂ) ⊗ₖ Dw := by
    rw [← mul_kronecker_mul, hDwD, Matrix.one_mul]
  rw [hV, e1, e2]
  calc (Dw ⊗ₖ (1 : Matrix T T ℂ)) * (Mᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        Pia *
        (((1 : Matrix T T ℂ) ⊗ₖ M) * ((1 : Matrix T T ℂ) ⊗ₖ Dw))
      = (Dw ⊗ₖ (1 : Matrix T T ℂ)) * ((Mᴴ ⊗ₖ (1 : Matrix T T ℂ)) *
        (Pia * ((1 : Matrix T T ℂ) ⊗ₖ M))) *
        ((1 : Matrix T T ℂ) ⊗ₖ Dw) := by simp only [Matrix.mul_assoc]
    _ = (Dw ⊗ₖ (1 : Matrix T T ℂ)) * Piq *
        ((1 : Matrix T T ℂ) ⊗ₖ Dw) := by
        rw [k1, ← Matrix.mul_assoc (Mᴴ ⊗ₖ _), e3, Matrix.one_mul]
    _ = Piq * (((1 : Matrix T T ℂ) ⊗ₖ Dw) *
        ((1 : Matrix T T ℂ) ⊗ₖ Dw)) := by
        rw [← k2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e4, hDwdef]

/-- **A map supported on `D` commuting with the right actions through `Πq` commutes with the right actions through the
compressed passage** (Section 15). -/
theorem compressPass_rightThrough_comm
    (k1 : Pia * ((1 : Matrix T T ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) ⊗ₖ (1 : Matrix Yw Yw ℂ))) =
      (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) ⊗ₖ (1 : Matrix Yw Yw ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Piq)
    (k2 : Piq * ((1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ))) =
      ((D ⊗ₖ (1 : Matrix Yw Yw ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Piq)
    (hpiso : pinᴴ * pin = 1) (hDs : Dᴴ = D) (hDD : D * D = D)
    (X : Matrix (T × ((Z × Tt) × Yw)) (T × ((Z × Tt) × Yw)) ℂ)
    (hXl : ((1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ))) * X = X)
    (hXr : X * ((1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ))) = X)
    (R : Matrix T T ℂ)
    (h : X * ((Piq)ᴴ *
        ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) * Piq) =
      ((Piq)ᴴ *
        ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) * Piq) * X) :
    X * ((((((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))ᴴ ⊗ₖ
        (1 : Matrix T T ℂ)) * Pia *
        ((1 : Matrix T T ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))))ᴴ *
        ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) *
        (((((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))ᴴ ⊗ₖ
        (1 : Matrix T T ℂ)) * Pia *
        ((1 : Matrix T T ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))))) =
      ((((((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))ᴴ ⊗ₖ
        (1 : Matrix T T ℂ)) * Pia *
        ((1 : Matrix T T ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))))ᴴ *
        ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) *
        (((((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))ᴴ ⊗ₖ
        (1 : Matrix T T ℂ)) * Pia *
        ((1 : Matrix T T ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix Tt Tt ℂ)) * D) ⊗ₖ (1 : Matrix Yw Yw ℂ))))) * X := by
  rw [compressPass_eq Pia Piq pin D k1 k2 hpiso hDs hDD]
  obtain ⟨E, hEdef⟩ : ∃ E, E = (1 : Matrix T T ℂ) ⊗ₖ (D ⊗ₖ (1 : Matrix Yw Yw ℂ)) := ⟨_, rfl⟩
  rw [← hEdef] at hXl hXr ⊢
  obtain ⟨Rq, hRq⟩ : ∃ Rq, Rq = Piqᴴ * ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) * Piq := ⟨_, rfl⟩
  rw [← hRq] at h
  have hEs : Eᴴ = E := by rw [hEdef, conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker,
    conjTranspose_one, hDs]
  have e : (Piq * E)ᴴ * ((1 : Matrix ((Z × Tt) × Yw) ((Z × Tt) × Yw) ℂ) ⊗ₖ R) * (Piq * E) = E * Rq * E := by
    rw [conjTranspose_mul, hEs, hRq]; simp only [Matrix.mul_assoc]
  rw [e]
  calc X * (E * Rq * E) = ((X * E) * Rq) * E := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = Rq * X := by rw [hXr, h, Matrix.mul_assoc, hXr]
    _ = E * (X * Rq) := by rw [← h, ← Matrix.mul_assoc, hXl]
    _ = E * Rq * E * X := by rw [Matrix.mul_assoc (E * Rq) E X, hXl, Matrix.mul_assoc, h]

end PinCompress

end SymPlGH.Evaluation.Odd
