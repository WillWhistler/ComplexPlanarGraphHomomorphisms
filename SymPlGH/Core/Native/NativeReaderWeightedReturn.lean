module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import Mathlib.Algebra.Module.Torsion.Free

/-!
# The weighted return selects the anchored spatial phase
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix

variable {I A X : Type} [Fintype I] [Fintype A] [Fintype X] [DecidableEq A]

/-- The anchor of the reader and the coefficient row resolution
choose a unit phase of its spatial current. The literal weighted
return is precisely the uniform atom of that anchored current. -/
theorem exists_anchoredReaderPhase
    (E : A → Matrix I I ℂ) (root : A) (η : I → ℂ) (etaLive : η ≠ 0)
    (uniform : ∀ a, E a *ᵥ η = if a = root then η else 0)
    (W : Matrix I I ℂ) (C : Matrix A X ℂ) (coiso : C * Cᴴ = 1)
    (L : X → Matrix I I ℂ) (ψ : X → ℂ) (norm : star ψ ⬝ᵥ ψ = 1)
    (coefficients : ∀ u, L u = ∑ a, C a u • (W * E a))
    (anchor : ∀ u, L u *ᵥ η = ψ u • η) :
    ∃ s : ℂ, star s * s = 1 ∧ (s • W) *ᵥ η = η ∧
      (∑ u, star (ψ u) • L u) = (s • W) * E root := by
  let w := W *ᵥ η
  have moved (a : A) : (W * E a) *ᵥ η = if a = root then w else 0 := by
    rw [← Matrix.mulVec_mulVec,uniform]
    by_cases same : a = root <;> simp [same,w]
  have relation (u : X) : C root u • w = ψ u • η := by
    rw [← anchor u,coefficients,Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,moved,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  obtain ⟨u,live⟩ : ∃ u, ψ u ≠ 0 := by
    by_contra! zero
    have h : ψ = 0 := funext zero
    simp [h] at norm
  let s := C root u / ψ u
  have anchored : s • w = η := by
    apply smul_right_injective (I → ℂ) live
    change ψ u • (s • w) = ψ u • η
    rw [smul_smul,mul_comm (ψ u),show s * ψ u = C root u from div_mul_cancel₀ _ live,
      relation]
  have wLive : w ≠ 0 := fun zero => etaLive (by simpa [zero] using anchored.symm)
  have rootCoeff (v : X) : C root v = s * ψ v := by
    apply smul_left_injective ℂ wLive
    change C root v • w = (s * ψ v) • w
    rw [relation, mul_comm s, ← smul_smul,anchored]
  have rows (a b : A) : (∑ v, C a v * star (C b v)) = if a = b then 1 else 0 := by
    have read := congrArg (fun M : Matrix A A ℂ => M a b) coiso
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using read
  have normalized : (∑ v, ψ v * star (ψ v)) = 1 := by
    simpa only [dotProduct,Pi.star_apply,mul_comm] using norm
  have unit : star s * s = 1 := by
    have weighted (v : X) : C root v * star (C root v) =
        (star s * s) * (ψ v * star (ψ v)) := by
      rw [rootCoeff,star_mul]
      ring
    simpa only [weighted,← Finset.mul_sum,normalized,mul_one,ite_true] using rows root root
  have sLive : s ≠ 0 := by
    intro zero
    simp [zero] at unit
  have projected (a : A) : (∑ v, star (ψ v) * C a v) = if a = root then s else 0 := by
    apply mul_left_cancel₀ (star_ne_zero.mpr sLive)
    calc
      _ = ∑ v, C a v * star (C root v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [rootCoeff,star_mul]
        ring
      _ = _ := by
        rw [rows]
        by_cases same : a = root <;> simp only [same,ite_true,ite_false,unit,mul_zero]
  refine ⟨s,unit,?_,?_⟩
  · rw [Matrix.smul_mulVec]
    exact anchored
  · calc
      _ = ∑ a, (∑ v, star (ψ v) * C a v) • (W * E a) := by
        simp only [coefficients,Finset.smul_sum,smul_smul,Finset.sum_smul]
        exact Finset.sum_comm
      _ = _ := by
        rw [Matrix.smul_mul]
        simp only [projected,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The conjugate coefficient row recovers the corresponding
occupied basis matrix from all of the original Kraus slices. -/
theorem readerSpatial_recover
    (E : A → Matrix I I ℂ) (W : Matrix I I ℂ)
    (C : Matrix A X ℂ) (coiso : C * Cᴴ = 1)
    (L : X → Matrix I I ℂ) (read : ∀ u, L u = ∑ a, C a u • (W * E a))
    (a : A) : (∑ u, star (C a u) • L u) = W * E a := by
  have row (a b : A) : (∑ u, star (C a u) * C b u) = if b = a then 1 else 0 := by
    have h := congrArg (fun M : Matrix A A ℂ => M b a) coiso
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,mul_comm] using h
  calc
    _ = ∑ b, (∑ u, star (C a u) * C b u) • (W * E b) := by
      simp only [read,Finset.smul_sum,smul_smul,Finset.sum_smul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [row,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable [DecidableEq I]

/-- A zero in every original Kraus slice is zero in the entire
spatial unitary. Each occupied basis matrix is recovered by
the conjugate coefficient row, and their sum is the unitary. -/
theorem readerSpatial_zero
    (E : A → Matrix I I ℂ) (resolves : (∑ a, E a) = 1) (W : Matrix I I ℂ)
    (C : Matrix A X ℂ) (coiso : C * Cᴴ = 1)
    (L : X → Matrix I I ℂ) (read : ∀ u, L u = ∑ a, C a u • (W * E a))
    (i j : I) (zero : ∀ u, L u i j = 0) : W i j = 0 := by
  have vanish (a : A) : (W * E a) i j = 0 := by
    rw [← readerSpatial_recover E W C coiso L read a]
    simp only [Matrix.sum_apply,Matrix.smul_apply,zero,smul_zero,Finset.sum_const_zero]
  have toSum : W = ∑ a, W * E a := by
    rw [← Matrix.mul_sum,resolves,Matrix.mul_one]
  rw [toSum,Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a _ => vanish a

end SymPlGH
