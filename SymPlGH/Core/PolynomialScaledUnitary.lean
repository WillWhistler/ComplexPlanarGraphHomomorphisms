module

public import SymPlGH.Core.ConjugatePolynomialIdentity
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Group.Graph
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Polynomial families with scalar Gram

Polarizing a scalar Gram identity gives the same identity at two
independent arguments. Evaluating the second argument at an
invertible member forces the first matrix to be proportional to
that member.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Matrix

private theorem conjugateCoefficients_eval {ι : Type*}
    (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval (star ∘ z) (map (starRingEnd ℂ) p) = star (eval z p) := by
  have paired : (eval (star ∘ z)).comp (map (starRingEnd ℂ)) =
      (starRingEnd ℂ).comp (eval z) := by
    apply MvPolynomial.ringHom_ext
    · simp
    · simp
  exact congrArg (fun f : MvPolynomial ι ℂ →+* ℂ => f p) paired

/-- A polynomial Gram with independent variables for the matrix
and its conjugate transpose. -/
def polynomialGramPair {ι : Type*} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (MvPolynomial ι ℂ)) :
    Matrix (Fin m) (Fin m) (MvPolynomial (ι ⊕ ι) ℂ) :=
  M.map (rename Sum.inl) * Mᵀ.map (fun p => rename Sum.inr (map (starRingEnd ℂ) p))

/-- Evaluation at two given arguments gives the polarized Gram. -/
theorem polynomialGramPair_eval {ι : Type*} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (MvPolynomial ι ℂ)) (z w : ι → ℂ) :
    (polynomialGramPair M).map (eval (Sum.elim z (star ∘ w))) =
      (M.map (eval z)) * (M.map (eval w))ᴴ := by
  unfold polynomialGramPair
  rw [Matrix.map_mul]
  have left :
      (M.map (rename Sum.inl)).map (eval (Sum.elim z (star ∘ w))) = M.map (eval z) := by
    funext i j
    exact eval_rename Sum.inl (Sum.elim z (star ∘ w)) (M i j)
  have right :
      (Mᵀ.map (fun p => rename Sum.inr (map (starRingEnd ℂ) p))).map
        (eval (Sum.elim z (star ∘ w))) = (M.map (eval w))ᴴ := by
    funext i j
    change eval (Sum.elim z (star ∘ w)) (rename Sum.inr (map (starRingEnd ℂ) (M j i))) =
      star (eval w (M j i))
    rw [eval_rename]
    exact conjugateCoefficients_eval (M j i) w
  rw [left,right]

/-- A polynomial family with scalar Gram on an infinite box is
projectively constant wherever its reference member is invertible. -/
theorem polynomialMatrix_smul_of_scalarGram_box {ι : Type*} {q : ℕ}
    (M : Matrix (Fin q) (Fin q) (MvPolynomial ι ℂ)) (a : Fin q)
    (real imag : ι → Set ℝ) (realInfinite : ∀ i, (real i).Infinite)
    (imagInfinite : ∀ i, (imag i).Infinite)
    (gram : ∀ u v : ι → ℝ, (∀ i, u i ∈ real i) → (∀ i, v i ∈ imag i) →
      let z (i : ι) := (u i : ℂ) + Complex.I * (v i : ℂ)
      ∃ c : ℂ, (M.map (eval z)) * (M.map (eval z))ᴴ = c • 1)
    (z₀ : ι → ℂ) (invertible : IsUnit (M.map (eval z₀))) :
    ∀ z : ι → ℂ, ∃ c : ℂ, M.map (eval z) = c • M.map (eval z₀) := by
  let G := polynomialGramPair M
  have off (i j : Fin q) (different : i ≠ j) : G i j = 0 := by
    apply mvPolynomial_eq_of_eval_conjugate_box _ _ real imag realInfinite imagInfinite
    intro u v hu hv
    obtain ⟨c,hc⟩ := gram u v hu hv
    let z (i : ι) := (u i : ℂ) + Complex.I * (v i : ℂ)
    have read := (polynomialGramPair_eval M z z).trans hc
    have entry := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A i j) read
    change eval (Sum.elim z (star ∘ z)) (G i j) = (c • (1 : Matrix (Fin q) (Fin q) ℂ)) i j at entry
    simpa only [Matrix.smul_apply,Matrix.one_apply_ne different,smul_zero,map_zero] using entry
  have diag (i : Fin q) : G i i = G a a := by
    apply mvPolynomial_eq_of_eval_conjugate_box _ _ real imag realInfinite imagInfinite
    intro u v hu hv
    obtain ⟨c,hc⟩ := gram u v hu hv
    let z (i : ι) := (u i : ℂ) + Complex.I * (v i : ℂ)
    have read := (polynomialGramPair_eval M z z).trans hc
    have entry (j : Fin q) : eval (Sum.elim z (star ∘ z)) (G j j) = c := by
      have eq := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A j j) read
      change eval (Sum.elim z (star ∘ z)) (G j j) =
        (c • (1 : Matrix (Fin q) (Fin q) ℂ)) j j at eq
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using eq
    exact (entry i).trans (entry a).symm
  have pair (z w : ι → ℂ) : (M.map (eval z)) * (M.map (eval w))ᴴ =
      eval (Sum.elim z (star ∘ w)) (G a a) • 1 := by
    rw [← polynomialGramPair_eval M z w]
    funext i j
    change eval (Sum.elim z (star ∘ w)) (G i j) =
      (eval (Sum.elim z (star ∘ w)) (G a a) • (1 : Matrix (Fin q) (Fin q) ℂ)) i j
    by_cases same : i = j
    · subst j
      simp only [diag i, Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    · simp only [off i j same,map_zero,Matrix.smul_apply,Matrix.one_apply_ne same,smul_zero]
  let coefficient (z : ι → ℂ) := eval (Sum.elim z (star ∘ z₀)) (G a a)
  have coefficientLive : coefficient z₀ ≠ 0 := by
    intro zero
    have vanishes : (M.map (eval z₀)) * (M.map (eval z₀))ᴴ = 0 := by
      have base := pair z₀ z₀
      change _ = coefficient z₀ • 1 at base
      rw [base,zero,zero_smul]
    let _ : Nonempty (Fin q) := ⟨a⟩
    exact not_isUnit_zero (vanishes ▸ invertible.mul invertible.star)
  intro z
  refine ⟨coefficient z / coefficient z₀, invertible.star.mul_left_inj.mp ?_⟩
  change M.map (eval z) * (M.map (eval z₀))ᴴ =
    ((coefficient z / coefficient z₀) • M.map (eval z₀)) * (M.map (eval z₀))ᴴ
  rw [Matrix.smul_mul]
  have first : (M.map (eval z)) * (M.map (eval z₀))ᴴ = coefficient z • 1 := pair z z₀
  have second : (M.map (eval z₀)) * (M.map (eval z₀))ᴴ = coefficient z₀ • 1 := pair z₀ z₀
  rw [first, second, smul_smul, div_mul_cancel₀ _ coefficientLive]

end SymPlGH
