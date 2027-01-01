module

public import SymPlGH.Core.AffinePolynomialTopology
public import SymPlGH.Core.Finite.FiniteTorusRelationTests
public import Mathlib.Topology.Irreducible
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Topology.WithTopology

/-!
# Uniform torus relations on affine closures

A uniform Laurent power relation extends to the zero-free points
of an affine polynomial closure. On the zero-free part of an
irreducible set its Laurent character has one constant value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {I K : Type*} [Fintype I] [Field K]

private def monomialPart (e : I → ℤ) : MvPolynomial I K :=
  ∏ i, X i ^ (e i).toNat

private def coordinateProduct : MvPolynomial I K :=
  ∏ i, X i

private theorem eval_coordinateProduct (x : I → K) :
    eval x coordinateProduct = ∏ i, x i := by
  simp only [coordinateProduct, map_prod, eval_X]

private theorem eval_monomialPart_eq (e : I → ℤ) (x : I → Kˣ) :
    eval (fun i => (x i : K)) (monomialPart e) =
      (torusCharacter (G := Kˣ) (fun i => ((e i).toNat : ℤ)) x : K) := by
  change eval (fun i => (x i : K)) (monomialPart e) =
    Units.coeHom K (∏ i, x i ^ ((e i).toNat : ℤ))
  simp only [monomialPart, map_prod, map_pow, eval_X, zpow_natCast, Units.coeHom_apply]

private theorem eval_laurentNumerator (e : I → ℤ) (x : I → Kˣ) :
    eval (fun i => (x i : K)) (monomialPart e) =
      (torusCharacter (G := Kˣ) e x : K) * eval (fun i => (x i : K)) (monomialPart (-e)) := by
  let pos (i : I) : ℤ := (e i).toNat
  let neg (i : I) : ℤ := (-e i).toNat
  have split : e = pos - neg := by
    funext i
    change e i = ((e i).toNat : ℤ) - ((-e i).toNat : ℤ)
    omega
  rw [eval_monomialPart_eq, eval_monomialPart_eq]
  change (torusCharacter (G := Kˣ) pos x : K) = (torusCharacter (G := Kˣ) e x : K) * (torusCharacter (G := Kˣ) neg x : K)
  rw [split, torusCharacter_sub]
  have h : torusCharacter pos x / torusCharacter neg x * torusCharacter neg x =
      torusCharacter pos x := by simp
  exact (congrArg (fun u : Kˣ => (u : K)) h).symm

private theorem eval_laurentDenominator_ne_zero (e : I → ℤ) (x : I → Kˣ) :
    eval (fun i => (x i : K)) (monomialPart (-e)) ≠ 0 := by
  rw [eval_monomialPart_eq]
  exact Units.ne_zero _

private theorem eval_powerDifference_iff (e : I → ℤ) (x : I → Kˣ) (n : ℕ) :
    eval (fun i => (x i : K)) (monomialPart e ^ n - monomialPart (-e) ^ n) = 0 ↔
      torusCharacter e x ^ n = 1 := by
  rw [map_sub, map_pow, map_pow, sub_eq_zero, eval_laurentNumerator, mul_pow]
  constructor
  · intro eq
    apply Units.ext
    change (torusCharacter (G := Kˣ) e x : K) ^ n = 1
    exact mul_right_cancel₀ (pow_ne_zero n (eval_laurentDenominator_ne_zero e x))
      (eq.trans (one_mul _).symm)
  · intro eq
    have h := congrArg (fun u : Kˣ => (u : K)) eq
    change (torusCharacter (G := Kˣ) e x : K) ^ n = 1 at h
    rw [h, one_mul]

/-- If a power of a torus character is one on the units of `S`, it is one on the units of the
    polynomial closure of `S`. -/
theorem torusCharacter_pow_eq_one_of_mem_polynomialClosure (S : Set (I → K))
    (e : I → ℤ) (n : ℕ)
    (uniform : ∀ x : I → Kˣ, (fun i => (x i : K)) ∈ S → torusCharacter e x ^ n = 1)
    (y : I → Kˣ) (member : (fun i => (y i : K)) ∈ polynomialClosure S) :
    torusCharacter e y ^ n = 1 := by
  let Q : MvPolynomial I K := monomialPart e ^ n - monomialPart (-e) ^ n
  let P : MvPolynomial I K := coordinateProduct * Q
  have vanishes : P ∈ vanishingPolynomials S := by
    intro x hx
    by_cases live : ∀ i, x i ≠ 0
    · let u (i : I) := Units.mk0 (x i) (live i)
      have hQ : eval x Q = 0 := (eval_powerDifference_iff e u n).mpr (uniform u hx)
      simp only [P, map_mul, hQ, mul_zero]
    · push Not at live
      obtain ⟨i, zero⟩ := live
      have hmask : eval x (coordinateProduct : MvPolynomial I K) = 0 := by
        rw [eval_coordinateProduct]
        exact Finset.prod_eq_zero (Finset.mem_univ i) zero
      simp only [P, map_mul, hmask, zero_mul]
  have mask : eval (fun i => (y i : K)) (coordinateProduct : MvPolynomial I K) ≠ 0 := by
    rw [eval_coordinateProduct]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero (y i)
  apply (eval_powerDifference_iff e y n).mp
  have zero := member P vanishes
  simp only [P, map_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left mask

omit [Fintype I] in
private theorem closed_eval_zero (P : MvPolynomial I K) :
    @IsClosed (I → K) (affinePolynomialTopology I K) {x | eval x P = 0} := by
  apply (isClosed_affinePolynomialTopology_iff _).mpr
  apply Set.Subset.antisymm
  · exact fun _ hx => hx P (fun _ h => h)
  · apply subset_polynomialClosure

/-- A finite-valued Laurent character is constant at all the unit
points of the same irreducible affine set. -/
theorem torusCharacter_eq_of_affineIrreducible (S : Set (I → K))
    (irreducible : @IsIrreducible (I → K) (affinePolynomialTopology I K) S)
    (e : I → ℤ) {n : ℕ} (positive : 0 < n)
    (uniform : ∀ x : I → Kˣ, (fun i => (x i : K)) ∈ S → torusCharacter e x ^ n = 1)
    (x y : I → Kˣ) (hx : (fun i => (x i : K)) ∈ S) (hy : (fun i => (y i : K)) ∈ S) :
    torusCharacter e x = torusCharacter e y := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let roots : Set K := {z | z ^ n = 1}
  have finite : roots.Finite := by
    simpa only [roots, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using
      Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero positive (1 : K))
  let bad : Set (I → K) := {u | eval u (coordinateProduct : MvPolynomial I K) = 0}
  let equation (z : K) : Set (I → K) :=
    {u | eval u (monomialPart e - C z * monomialPart (-e)) = 0}
  let cover := insert bad (finite.toFinset.image equation)
  have closed : ∀ A ∈ cover, IsClosed A := by
    intro A hA
    rcases Finset.mem_insert.mp hA with eq | mem
    · rw [eq]
      exact closed_eval_zero _
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp mem
      exact closed_eval_zero _
  have covers : S ⊆ ⋃₀ (cover : Set (Set (I → K))) := by
    intro u hu
    apply Set.mem_sUnion.mpr
    by_cases live : ∀ i, u i ≠ 0
    · let U (i : I) := Units.mk0 (u i) (live i)
      let z : K := (torusCharacter (G := Kˣ) e U : K)
      have hz : z ∈ roots := by
        have h := congrArg (fun a : Kˣ => (a : K)) (uniform U hu)
        exact h
      refine ⟨equation z, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨z, finite.mem_toFinset.mpr hz, rfl⟩), ?_⟩
      change eval u (monomialPart e - C z * monomialPart (-e)) = 0
      rw [map_sub, map_mul, eval_C, sub_eq_zero]
      exact eval_laurentNumerator e U
    · push Not at live
      obtain ⟨i, zero⟩ := live
      refine ⟨bad, Finset.mem_insert_self .., ?_⟩
      change eval u (coordinateProduct : MvPolynomial I K) = 0
      rw [eval_coordinateProduct]
      exact Finset.prod_eq_zero (Finset.mem_univ i) zero
  obtain ⟨A, hA, sub⟩ := isIrreducible_iff_sUnion_isClosed.mp irreducible cover closed covers
  rcases Finset.mem_insert.mp hA with eq | mem
  · have impossible := sub hx
    rw [eq] at impossible
    change eval (fun i => (x i : K)) (coordinateProduct : MvPolynomial I K) = 0 at impossible
    rw [eval_coordinateProduct] at impossible
    exact False.elim (Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i)) impossible)
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp mem
    have characterAt (u : I → Kˣ) (hU : (fun i => (u i : K)) ∈ S) :
        (torusCharacter (G := Kˣ) e u : K) = z := by
      have h := sub hU
      change eval (fun i => (u i : K)) (monomialPart e - C z * monomialPart (-e)) = 0 at h
      rw [map_sub, map_mul, eval_C, sub_eq_zero, eval_laurentNumerator] at h
      exact mul_right_cancel₀ (eval_laurentDenominator_ne_zero e u) h
    exact Units.ext ((characterAt x hx).trans (characterAt y hy).symm)

end SymPlGH
