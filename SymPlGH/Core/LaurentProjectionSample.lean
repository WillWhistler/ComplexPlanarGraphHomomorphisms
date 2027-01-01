module

public import SymPlGH.Core.LaurentNonvanishing

/-!
# A common Laurent sample with active characters and a live projection

A nonzero entry of the original projected block gives one
nonzero polynomial test. Combine it with the finitely many
nonconstant character tests over the same coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical Matrix

variable {K T I : Type} [Field K] [CharZero K] [Fintype T] [Fintype I]
variable {m n : ℕ}

/-- One projected entry is nonzero precisely off the zero set of
its cleared polynomial, on the torus. -/
theorem exists_nonzero_laurent_projection_test
    (A : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin m) (Fin m) K)
    (exponent : Fin m → Fin n → T → ℤ) (i : Fin m) (j : Fin n)
    (reference : (P * A) i j ≠ 0) :
    ∃ p : MvPolynomial T K, p ≠ 0 ∧
      ∀ z : T → K, (∀ t, z t ≠ 0) →
        (eval z p ≠ 0 ↔ (P * Matrix.of (finiteLaurentRowTable A exponent z)) i j ≠ 0) := by
  let table := Matrix.of (finiteLaurentClearedPolynomial A exponent)
  let project := P.map (C : K →+* MvPolynomial T K) * table
  let p := project i j
  have evaluate (z : T → K) (live : ∀ t, z t ≠ 0) :
      project.map (eval z) = finiteLaurentClearingScalar exponent z •
        (P * Matrix.of (finiteLaurentRowTable A exponent z)) := by
    have pRead : (P.map (C : K →+* MvPolynomial T K)).map (eval z) = P := by
      ext i j
      exact eval_C (P i j)
    have cleared : table.map (eval z) = finiteLaurentClearingScalar exponent z •
        Matrix.of (finiteLaurentRowTable A exponent z) :=
      finiteLaurentClearedMatrix_eval (fun i j => A i j) exponent z live
    unfold project
    rw [Matrix.map_mul,pRead,cleared,Matrix.mul_smul]
  have read (z : T → K) (live : ∀ t, z t ≠ 0) :
      eval z p = finiteLaurentClearingScalar exponent z *
        (P * Matrix.of (finiteLaurentRowTable A exponent z)) i j :=
    congrFun (congrFun (evaluate z live) i) j
  have atOne : Matrix.of (finiteLaurentRowTable A exponent (1 : T → K)) = A := by
    ext x y
    simp [finiteLaurentRowTable]
  have nonzero : p ≠ 0 := by
    intro zero
    have evalOne := read 1 (fun _ => one_ne_zero)
    rw [zero,map_zero,atOne] at evalOne
    exact mul_ne_zero (finiteLaurentClearingScalar_ne_zero exponent 1 (fun _ => one_ne_zero))
      reference evalOne.symm
  refine ⟨p,nonzero,fun z live => ?_⟩
  rw [read z live,mul_ne_zero_iff]
  exact and_iff_right (finiteLaurentClearingScalar_ne_zero exponent z live)

/-- A single nonzero-coordinate choice keeps the projection
live and avoids one at every specified nonconstant character. -/
theorem exists_liveProjection_activeLaurentSample
    (A : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin m) (Fin m) K)
    (exponent : Fin m → Fin n → T → ℤ) (i : Fin m) (j : Fin n)
    (reference : (P * A) i j ≠ 0) (coef : I → K) (character : I → T → ℤ)
    (nonconstant : ∀ v, character v ≠ 0) :
    ∃ z : T → K, (∀ t, z t ≠ 0) ∧
      (P * Matrix.of (finiteLaurentRowTable A exponent z)) i j ≠ 0 ∧
      ∀ v, coef v * (∏ t, z t ^ character v t) ≠ 1 := by
  obtain ⟨p,pLive,projected⟩ := exists_nonzero_laurent_projection_test A P exponent i j reference
  have characters (v : I) := exists_nonzero_laurent_character_test (character v) (nonconstant v) (coef v)
  choose targets targetLive reads using characters
  let test : Unit ⊕ I → MvPolynomial T K := Sum.elim (fun _ => p) targets
  have nonzero (s : Unit ⊕ I) : test s ≠ 0 := by
    rcases s with _ | v
    · exact pLive
    · exact targetLive v
  let _ : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  obtain ⟨z,live,tests⟩ := exists_torus_eval_ne_zero test nonzero
  exact ⟨z,live,(projected z live).mp (tests (.inl ())),fun v => (reads v z live).mp (tests (.inr v))⟩

end SymPlGH
