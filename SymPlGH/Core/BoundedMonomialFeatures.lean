module

public import SymPlGH.Core.PolynomialFeatureClosureSpan
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Fintype

/-!
# Polynomially many bounded monomial features

For a fixed finite coordinate set, total-degree at most `n` monomials
form a finite feature space of size at most `(n + 1) ^ card C`.
This is the explicit feature index required by finite-monoid
interpolation; it does not choose a basis of positive words.
-/

@[expose] public section

namespace SymPlGH

variable (C F : Type) [Fintype C] [DecidableEq C] [Field F]

/-- Exponents of one monomial of total degree at most `n`.
The finite function representation makes the feature list enumerable. -/
def BoundedMonomialExponent (n : ℕ) :=
  { e : C → Fin (n + 1) // ∑ c, (e c).val ≤ n }

instance (n : ℕ) : Fintype (BoundedMonomialExponent C n) :=
  by
    unfold BoundedMonomialExponent
    infer_instance

/-- The monomial indexed by one bounded exponent vector. -/
noncomputable def boundedMonomial (n : ℕ)
    (e : BoundedMonomialExponent C n) : MvPolynomial C F :=
  ∏ c : C, MvPolynomial.X c ^ (e.1 c).val

/-- Interpret the finite exponent table as a finitely supported exponent. -/
noncomputable def boundedExponentFinsupp (n : ℕ)
    (e : BoundedMonomialExponent C n) : C →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun c => (e.1 c).val)

/-- The finitely supported function of a bounded exponent takes the exponent value at each colour. -/
@[simp] theorem boundedExponentFinsupp_apply (n : ℕ)
    (e : BoundedMonomialExponent C n) (c : C) :
    boundedExponentFinsupp C n e c = (e.1 c).val := rfl

/-- A bounded monomial is the monomial of its exponent. -/
theorem boundedMonomial_eq_monomial (n : ℕ)
    (e : BoundedMonomialExponent C n) :
    boundedMonomial C F n e =
      MvPolynomial.monomial (boundedExponentFinsupp C n e) 1 := by
  classical
  have h : Finsupp.indicator Finset.univ
      (fun c (_ : c ∈ (Finset.univ : Finset C)) => (e.1 c).val) =
      boundedExponentFinsupp C n e := by
    apply Finsupp.ext
    intro c
    simp [boundedExponentFinsupp]
  rw [boundedMonomial, ← h]
  exact
    (MvPolynomial.prod_X_pow
      (fun c : C => (e.1 c).val) Finset.univ :
      ∏ c : C, MvPolynomial.X c ^ (e.1 c).val =
        MvPolynomial.monomial
          (Finsupp.indicator Finset.univ
            (fun c _ => (e.1 c).val)) (1 : F))

/-- Every exponent of total degree at most `n` is represented by the
finite feature type. -/
theorem boundedExponentFinsupp_surjective_of_sum_le (n : ℕ)
    (s : C →₀ ℕ) (hs : s.sum (fun _ k => k) ≤ n) :
    ∃ e : BoundedMonomialExponent C n,
      boundedExponentFinsupp C n e = s := by
  classical
  let e : C → Fin (n + 1) := fun c =>
    ⟨s c, Nat.lt_succ_of_le
      ((Finsupp.single_eval_le_sum s rfl (fun _ => Nat.zero_le _) c).trans hs)⟩
  have he : (∑ c, (e c).val) ≤ n := by
    simpa [e, Finsupp.sum_fintype] using hs
  refine ⟨⟨e, he⟩, ?_⟩
  apply Finsupp.ext
  intro c
  rfl

/-- The feature vector of all monomials of total degree at most `n`. -/
noncomputable def boundedMonomialFeatureVector (n : ℕ)
    (coordinates : C → F) : BoundedMonomialExponent C n → F :=
  polynomialFeatureVector (boundedMonomial C F n) coordinates

/-- A bounded monomial evaluates to the product of the coordinate powers. -/
theorem boundedMonomial_eval (n : ℕ)
    (e : BoundedMonomialExponent C n) (coordinates : C → F) :
    MvPolynomial.eval coordinates (boundedMonomial C F n e) =
      ∏ c : C, coordinates c ^ (e.1 c).val := by
  simp [boundedMonomial]

/-- The bounded monomial feature at an exponent is the corresponding monomial in the coordinates. -/
theorem boundedMonomialFeatureVector_apply (n : ℕ)
    (e : BoundedMonomialExponent C n) (coordinates : C → F) :
    boundedMonomialFeatureVector C F n coordinates e =
      ∏ c : C, coordinates c ^ (e.1 c).val := by
  exact boundedMonomial_eval C F n e coordinates

end SymPlGH
