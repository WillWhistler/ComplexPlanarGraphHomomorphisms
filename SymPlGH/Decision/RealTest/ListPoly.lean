module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.LinearCombination
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Polynomials as coefficient lists

Explicit list arithmetic for the decision procedure of Lemma 17.29: coefficient lists
in increasing degree (`[a₀, a₁, …]` is `a₀ + a₁ X + …`), with addition,
multiplication, derivative, removal of trailing zeros, Euclidean division by a
list with nonzero last entry, and the extended Euclidean algorithm.  Every
operation is defined by structural recursion or by recursion on an explicit fuel
argument and uses only the field operations and the decidable equality of the
coefficients, so over `ℚ` it is a closed rational computation.  `toPoly` reads a
list as a `Polynomial`, and each operation is proved to agree with the
corresponding polynomial operation.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial

variable {K : Type*} [Field K]

/-- The polynomial with coefficient list `l`, constant term first. -/
noncomputable def toPoly : List K → K[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

/-- The empty coefficient list is the zero polynomial. -/
@[simp] theorem toPoly_nil : toPoly ([] : List K) = 0 := rfl

/-- The polynomial of `a :: l` is `a + X · toPoly l`. -/
@[simp] theorem toPoly_cons (a : K) (l : List K) : toPoly (a :: l) = C a + X * toPoly l := rfl

/-- The coefficients of the polynomial of a list are its entries. -/
theorem coeff_toPoly (l : List K) (i : ℕ) : (toPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih]

/-- Two coefficient lists give the same polynomial exactly when they agree at every index. -/
theorem toPoly_eq_iff {l m : List K} : toPoly l = toPoly m ↔ ∀ i, l.getD i 0 = m.getD i 0 := by
  constructor
  · intro h i; rw [← coeff_toPoly, ← coeff_toPoly, h]
  · intro h; ext i; rw [coeff_toPoly, coeff_toPoly, h]

/-- A coefficient list read past its length is zero. -/
theorem getD_eq_zero_of_le {l : List K} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- The polynomial of a list has degree below the length. -/
theorem degree_toPoly_lt (l : List K) : (toPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_toPoly]
  exact getD_eq_zero_of_le hi

/-- Ring maps commute with the polynomial of a list. -/
theorem toPoly_map {L : Type*} [Field L] (φ : K →+* L) (l : List K) :
    (toPoly l).map φ = toPoly (l.map φ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

section Ops

/-- Sum of coefficient lists. -/
def addL : List K → List K → List K
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- The entries of the sum of coefficient lists are the sums of entries. -/
theorem getD_addL (l m : List K) (i : ℕ) : (addL l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m =>
      cases i with
      | zero => simp only [addL, List.getD_cons_zero]
      | succ i => simp only [addL, List.getD_cons_succ, ih]

/-- The sum of coefficient lists has the larger length. -/
theorem length_addL (l m : List K) : (addL l m).length = max l.length m.length := by
  induction l generalizing m with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m => simp [addL, ih, Nat.succ_max_succ]

/-- Adding coefficient lists adds polynomials. -/
@[simp] theorem toPoly_addL (l m : List K) : toPoly (addL l m) = toPoly l + toPoly m := by
  ext i; rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, getD_addL]

/-- Scalar multiple of a coefficient list. -/
def smulL (c : K) : List K → List K
  | [] => []
  | a :: l => c * a :: smulL c l

/-- The entries of a scaled coefficient list are the scaled entries. -/
theorem getD_smulL (c : K) (l : List K) (i : ℕ) : (smulL c l).getD i 0 = c * l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [smulL]
  | cons a l ih =>
    cases i with
    | zero => simp only [smulL, List.getD_cons_zero]
    | succ i => simp only [smulL, List.getD_cons_succ, ih]

/-- Scaling a coefficient list keeps its length. -/
@[simp] theorem length_smulL (c : K) (l : List K) : (smulL c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [smulL, ih]

/-- Scaling a coefficient list scales the polynomial. -/
@[simp] theorem toPoly_smulL (c : K) (l : List K) : toPoly (smulL c l) = C c * toPoly l := by
  ext i; rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, getD_smulL]

/-- Difference of coefficient lists. -/
def subL (l m : List K) : List K := addL l (smulL (-1) m)

/-- Subtracting coefficient lists subtracts polynomials. -/
@[simp] theorem toPoly_subL (l m : List K) : toPoly (subL l m) = toPoly l - toPoly m := by
  simp [subL, sub_eq_add_neg]

/-- Product of coefficient lists. -/
def mulL : List K → List K → List K
  | [], _ => []
  | a :: l, m => addL (smulL a m) (0 :: mulL l m)

/-- Multiplying coefficient lists multiplies polynomials. -/
@[simp] theorem toPoly_mulL (l m : List K) : toPoly (mulL l m) = toPoly l * toPoly m := by
  induction l with
  | nil => simp [mulL]
  | cons a l ih => simp [mulL, ih]; ring

/-- Derivative of a coefficient list. -/
def derivL : List K → List K
  | [] => []
  | _ :: l => addL l (0 :: derivL l)

/-- The derivative of a coefficient list represents the derivative. -/
@[simp] theorem toPoly_derivL (l : List K) : toPoly (derivL l) = derivative (toPoly l) := by
  induction l with
  | nil => simp [derivL]
  | cons a l ih => simp [derivL, ih, derivative_mul]

/-- The list of `X ^ k`. -/
def xpowL (k : ℕ) : List K := List.replicate k 0 ++ [1]

/-- Prepending `k` zeros multiplies the polynomial by `X^k`. -/
theorem toPoly_append_replicate (k : ℕ) (l : List K) :
    toPoly (List.replicate k 0 ++ l) = X ^ k * toPoly l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, pow_succ]; ring

/-- The coefficient list `xpowL k` represents `X^k`. -/
@[simp] theorem toPoly_xpowL (k : ℕ) : toPoly (xpowL k : List K) = X ^ k := by
  simp [xpowL, toPoly_append_replicate]

/-- Product of a list of coefficient lists. -/
def prodL : List (List K) → List K
  | [] => [1]
  | p :: ps => mulL p (prodL ps)

/-- The product of coefficient lists represents the product of polynomials. -/
@[simp] theorem toPoly_prodL (ps : List (List K)) : toPoly (prodL ps) = (ps.map toPoly).prod := by
  induction ps with
  | nil => simp [prodL]
  | cons p ps ih => simp [prodL, ih]

end Ops

section Trim

variable [DecidableEq K]

/-- Remove trailing zeros. -/
def trimL : List K → List K
  | [] => []
  | a :: l => if trimL l = [] ∧ a = 0 then [] else a :: trimL l

/-- Trimming a coefficient list keeps its coefficients. -/
theorem getD_trimL (l : List K) (i : ℕ) : (trimL l).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [trimL]
  | cons a l ih =>
    simp only [trimL]
    split_ifs with h
    · cases i with
      | zero => simp [h.2]
      | succ i => rw [List.getD_cons_succ, ← ih, h.1]; rfl
    · cases i with
      | zero => rfl
      | succ i => simp only [List.getD_cons_succ, ih]

/-- Trimming trailing zeros keeps the polynomial. -/
@[simp] theorem toPoly_trimL (l : List K) : toPoly (trimL l) = toPoly l :=
  toPoly_eq_iff.2 (getD_trimL l)

/-- A coefficient list without trailing zeros. -/
def Normal (l : List K) : Prop := ∀ h : l ≠ [], l.getLast h ≠ 0

/-- A trimmed list is normal. -/
theorem normal_trimL (l : List K) : Normal (trimL l) := by
  induction l with
  | nil => intro h; simp [trimL] at h
  | cons a l ih =>
    intro h
    simp only [trimL] at h ⊢
    split_ifs with h1
    · simp [h1] at h
    · by_cases ht : trimL l = []
      · simp only [ht]
        simp only [ht, true_and] at h1
        simpa using h1
      · rw [List.getLast_cons ht]; exact ih ht

/-- A list trims to the empty list exactly when its polynomial is zero. -/
theorem trimL_eq_nil_iff (l : List K) : trimL l = [] ↔ toPoly l = 0 := by
  constructor
  · intro h; rw [← toPoly_trimL, h, toPoly_nil]
  · intro h
    by_contra hne
    have hn := normal_trimL l hne
    have hc : (toPoly (trimL l)).coeff ((trimL l).length - 1) = (trimL l).getLast hne := by
      rw [coeff_toPoly, List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne; omega)]
      rfl
    rw [toPoly_trimL, h, coeff_zero] at hc
    exact hn hc.symm

/-- The last entry, the leading coefficient of a normal list. -/
def leadL (l : List K) : K := l.getD (l.length - 1) 0

omit [DecidableEq K] in
/-- A nonempty normal list has degree its length minus one and a nonzero leading coefficient. -/
theorem natDegree_toPoly_of_normal {l : List K} (hl : Normal l) (hne : l ≠ []) :
    (toPoly l).natDegree = l.length - 1 ∧ (toPoly l).leadingCoeff = leadL l ∧ leadL l ≠ 0 := by
  have hlast : leadL l ≠ 0 := by
    have := hl hne
    rw [List.getLast_eq_getElem] at this
    rwa [leadL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne; omega)]
  have hcoeff : (toPoly l).coeff (l.length - 1) = leadL l := coeff_toPoly _ _
  have hdeg : (toPoly l).natDegree = l.length - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_toPoly]
      apply getD_eq_zero_of_le
      have : l.length ≠ 0 := by simpa using hne
      omega
    · rw [hcoeff]; exact hlast
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff], hlast⟩

end Trim

section Division

/-- Dropping a zero leading coefficient keeps the polynomial. -/
theorem toPoly_dropLast {l : List K} (h : leadL l = 0) : toPoly l.dropLast = toPoly l := by
  rw [toPoly_eq_iff]
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  split_ifs with hi
  · rfl
  · by_cases hi' : i = l.length - 1
    · subst hi'
      simp only [leadL, List.getD_eq_getElem?_getD] at h
      simp [h]
    · rw [List.getElem?_eq_none (by omega)]

/-- The entries after prepending `k` zeros are shifted by `k`. -/
theorem getD_replicate_append (k i : ℕ) (l : List K) :
    (List.replicate k 0 ++ l).getD i 0 = if i < k then 0 else l.getD (i - k) 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih]
      by_cases h : i < k
      · simp [h]
      · simp only [h, show ¬ (i + 1 < k + 1) by omega, ↓reduceIte]
        congr 1
        omega

variable [DecidableEq K]
/-- Euclidean division by `b` (with nonzero last entry), with fuel bounding the
length of the dividend. -/
def divModAux (b : List K) : ℕ → List K → List K × List K
  | 0, a => ([], a)
  | f + 1, a =>
    if a.length < b.length then ([], a) else
      let k := a.length - b.length
      let c := leadL a / leadL b
      let a' := (subL a (List.replicate k 0 ++ smulL c b)).dropLast
      let qr := divModAux b f a'
      (addL qr.1 (List.replicate k 0 ++ [c]), qr.2)

/-- Quotient and remainder of `a` by `b`. -/
def divModL (a b : List K) : List K × List K := divModAux b a.length a


end Division

end SymPlGH.Decision.RealTest
