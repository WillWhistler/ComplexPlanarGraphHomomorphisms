module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Reading ordered coefficient pairs from complex moments

An equality of squared moduli on a grid of two infinite real sets
implies equality of every ordered coefficient product. The invertible
linear substitution separates the variable from its conjugate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open MvPolynomial
open scoped BigOperators Classical

private def conjugateCoordinates : Bool → MvPolynomial Bool ℂ
  | false => X false + C Complex.I * X true
  | true => X false - C Complex.I * X true

private def realCoordinates : Bool → MvPolynomial Bool ℂ
  | false => C (1 / 2) * (X false + X true)
  | true => C (1 / (2 * Complex.I)) * (X false - X true)

private theorem conjugateCoordinateSubstitution_injective :
    Function.Injective (aeval (R := ℂ) conjugateCoordinates) := by
  have cancel : (aeval (R := ℂ) realCoordinates).comp (aeval conjugateCoordinates) = AlgHom.id ℂ _ := by
    apply algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    have hI : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by
      field_simp [Complex.I_ne_zero]
    have hhalf : C (1 / 2 : ℂ) + C (1 / 2 : ℂ) = (1 : MvPolynomial Bool ℂ) := by
      rw [← map_add]
      norm_num
    cases j <;>
      simp only [conjugateCoordinates, realCoordinates, map_add, map_sub, map_mul, aeval_X,
        aeval_C, MvPolynomial.algebraMap_eq] <;>
      rw [← mul_assoc, ← map_mul, hI]
    · calc
        _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X false := by ring
        _ = _ := by rw [hhalf, one_mul]
    · calc
        _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * X true := by ring
        _ = _ := by rw [hhalf, one_mul]
  have inverse : Function.LeftInverse (aeval (R := ℂ) realCoordinates)
      (aeval (R := ℂ) conjugateCoordinates) := fun p => DFunLike.congr_fun cancel p
  exact inverse.injective

private def momentPairPowers (u v : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false u + Finsupp.single true v

private theorem momentPairPowers_injective (u v u' v' : ℕ)
    (h : momentPairPowers u v = momentPairPowers u' v') : u = u' ∧ v = v' := by
  constructor
  · simpa [momentPairPowers] using congrFun (congrArg DFunLike.coe h) false
  · simpa [momentPairPowers] using congrFun (congrArg DFunLike.coe h) true

private def normProductPolynomial {I : Type} [Fintype I]
    (power : I → ℕ) (coeff : I → ℂ) : MvPolynomial Bool ℂ :=
  ∑ i : I, ∑ j : I, monomial (momentPairPowers (power i) (power j)) (coeff i * star (coeff j))

private theorem normProductPolynomial_eval {I : Type} [Fintype I]
    (power : I → ℕ) (coeff : I → ℂ) (z : ℂ) :
    eval (fun b : Bool => cond b (star z) z) (normProductPolynomial power coeff) =
      (∑ i, coeff i * z ^ power i) * star (∑ i, coeff i * z ^ power i) := by
  unfold normProductPolynomial
  simp only [Complex.star_def, map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have single (b : Bool) (n : ℕ) :
      (Finsupp.single b n).prod (fun x k => (cond x ((starRingEnd ℂ) z) z) ^ k) =
        (cond b ((starRingEnd ℂ) z) z) ^ n := Finsupp.prod_single_index (pow_zero _)
  simp only [eval_monomial, momentPairPowers,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    single, Bool.cond_false, Bool.cond_true, map_mul, map_pow]
  ring

private theorem normProductPolynomial_coefficient {I : Type} [Fintype I]
    (power : I → ℕ) (injective : Function.Injective power) (coeff : I → ℂ) (i j : I) :
    (normProductPolynomial power coeff).coeff (momentPairPowers (power i) (power j)) =
      coeff i * star (coeff j) := by
  unfold normProductPolynomial
  simp only [coeff_sum, coeff_monomial]
  have read (u v : I) :
      momentPairPowers (power i) (power j) = momentPairPowers (power u) (power v) ↔
        i = u ∧ j = v :=
    ⟨fun h => let pair := momentPairPowers_injective _ _ _ _ h
      ⟨injective pair.1, injective pair.2⟩,
      fun h => by rw [h.1, h.2]⟩
  simp only [read, ite_and]
  simp

/-- Independent real and imaginary coordinates determine every ordered
coefficient product for an injective list of powers. -/
theorem normProduct_coefficients_eq_of_complexGrid {I : Type} [Fintype I]
    (power : I → ℕ) (injective : Function.Injective power) (left right : I → ℂ)
    (re im : Set ℝ) (hre : re.Infinite) (him : im.Infinite)
    (grid : ∀ x ∈ re, ∀ y ∈ im, let z := (x : ℂ) + Complex.I * (y : ℂ)
      (∑ i, left i * z ^ power i) * star (∑ i, left i * z ^ power i) =
        (∑ i, right i * z ^ power i) * star (∑ i, right i * z ^ power i)) :
    ∀ i j, left i * star (left j) = right i * star (right j) := by
  let box : Bool → Set ℂ := fun b => (Complex.ofReal) '' cond b im re
  have hbox (b : Bool) : (box b).Infinite := by
    cases b
    · exact hre.image Complex.ofReal_injective.injOn
    · exact him.image Complex.ofReal_injective.injOn
  have translated : aeval conjugateCoordinates (normProductPolynomial power left) =
      aeval conjugateCoordinates (normProductPolynomial power right) := by
    apply MvPolynomial.funext_set box hbox
    intro p hp
    have hp' (b : Bool) : p b ∈ box b := hp b (Set.mem_univ _)
    obtain ⟨x, hx, hpx⟩ := hp' false
    obtain ⟨y, hy, hpy⟩ := hp' true
    let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    have hread (b : Bool) : eval p (conjugateCoordinates b) = cond b (star z) z := by
      cases b
      · simp [conjugateCoordinates, z, ← hpx, ← hpy]
      · simp [conjugateCoordinates, z, ← hpx, ← hpy, Complex.star_def,
          sub_eq_add_neg, mul_comm Complex.I]
    have afterComp (f : MvPolynomial Bool ℂ) :
        eval p (aeval conjugateCoordinates f) = eval (fun b : Bool => cond b (star z) z) f := by
      change (aeval (R := ℂ) p) (aeval conjugateCoordinates f) = _
      rw [comp_aeval_apply, show (fun b => aeval p (conjugateCoordinates b)) =
        (fun b : Bool => cond b (star z) z) from funext hread]
      rfl
    rw [afterComp, afterComp, normProductPolynomial_eval, normProductPolynomial_eval]
    exact grid x hx y hy
  have equal := conjugateCoordinateSubstitution_injective translated
  intro i j
  rw [← normProductPolynomial_coefficient power injective left,
    ← normProductPolynomial_coefficient power injective right, equal]

end SymPlGH.TwoSorted
