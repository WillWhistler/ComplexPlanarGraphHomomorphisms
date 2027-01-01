module

public import SymPlGH.Decision.RealTest.Univariate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.GetD

/-!
# Multivariate integer polynomials as monomial lists, and their fractions

The parametric elimination of Section 45
works with coefficients that are polynomials in the remaining variables.  It
"retains the nonzero denominators", so coefficients are fractions of such
polynomials.

* `MPoly` is a list of monomials `(c, e)`: an integer coefficient and an
  exponent list, `e[i]` the exponent of variable `i`.  Lists are not
  normalized: no zero test on an `MPoly` is ever made syntactically, all such
  tests are sign conditions handed to the caller.
* `MPoly.eval y p` evaluates at `y : ℕ → R` in a commutative ring; addition is
  concatenation, multiplication the list of pairwise products.
* `MPoly.coeffs p` writes `p` as a polynomial in variable `0` with
  coefficients in the remaining variables (`eval_coeffs`).
* `Frac` is a pair (numerator, denominator); `Frac.ev` evaluates it in a field,
  `Frac.Good` says the denominator does not vanish.  Each operation commutes
  with evaluation at good fractions.

Everything here uses only lists of integers and naturals, so the operations
are programs of the language `SymPlGH.Algorithm.Language` (see
`RealTest/Programs`).
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial

/-- A monomial: integer coefficient and exponent list. -/
abbrev Mono := ℤ × List ℕ

/-- A polynomial with integer coefficients in the variables `0, 1, 2, …`. -/
abbrev MPoly := List Mono

/-- The environment `x, y 0, y 1, …`. -/
def scons {R : Type*} (x : R) (y : ℕ → R) : ℕ → R
  | 0 => x
  | i + 1 => y i

/-- The extended assignment `scons x y` has value `x` at `0`. -/
@[simp] theorem scons_zero {R : Type*} (x : R) (y : ℕ → R) : scons x y 0 = x := rfl
/-- The extended assignment `scons x y` has value `y i` at `i + 1`. -/
@[simp] theorem scons_succ {R : Type*} (x : R) (y : ℕ → R) (i : ℕ) :
    scons x y (i + 1) = y i := rfl

namespace MPoly

section Eval

variable {R : Type*} [CommRing R]

/-- `∏ᵢ y i ^ e[i]`. -/
def monoEval (y : ℕ → R) : List ℕ → R
  | [] => 1
  | k :: e => y 0 ^ k * monoEval (fun i => y (i + 1)) e

/-- Evaluation of a polynomial. -/
def eval (y : ℕ → R) (p : MPoly) : R := (p.map fun m => (m.1 : R) * monoEval y m.2).sum

/-- A monomial with exponent list `e` evaluates to `∏ yᵢ^eᵢ` over any range covering `e`. -/
theorem monoEval_eq_prod (y : ℕ → R) (e : List ℕ) (N : ℕ) (hN : e.length ≤ N) :
    monoEval y e = ∏ i ∈ Finset.range N, y i ^ e.getD i 0 := by
  induction e generalizing y N with
  | nil => simp [monoEval]
  | cons k e ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.prod_range_succ', monoEval, ih (fun i => y (i + 1)) N (by simpa using hN)]
    simp [mul_comm]

/-- Exponent addition with padding. -/
def addExp (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

/-- The sum of two exponent lists adds their entries. -/
theorem getD_addExp (e f : List ℕ) (i : ℕ) :
    (addExp e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  by_cases h : i < max e.length f.length
  · simp [addExp, List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp [addExp]; omega),
      List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- The monomial of a sum of exponent lists is the product of the monomials. -/
theorem monoEval_addExp (y : ℕ → R) (e f : List ℕ) :
    monoEval y (addExp e f) = monoEval y e * monoEval y f := by
  set N := max e.length f.length
  rw [monoEval_eq_prod y _ N (by simp [addExp, N]), monoEval_eq_prod y e N (by omega),
    monoEval_eq_prod y f N (by omega), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [getD_addExp, pow_add]

/-- The empty monomial evaluates to one. -/
@[simp] theorem monoEval_nil (y : ℕ → R) : monoEval y [] = 1 := rfl

/-- A monomial at a point with `x` prepended is `x` to the first exponent times the rest. -/
theorem monoEval_scons (x : R) (y : ℕ → R) (e : List ℕ) :
    monoEval (scons x y) e = x ^ e.headD 0 * monoEval y e.tail := by
  cases e with
  | nil => simp [monoEval]
  | cons k e => simp only [monoEval, scons_zero, List.headD_cons, List.tail_cons]; rfl

/-- The constant `c`. -/
def const (c : ℤ) : MPoly := [(c, [])]

/-- Variable `i`. -/
def var (i : ℕ) : MPoly := [(1, List.replicate i 0 ++ [1])]

/-- Sum: concatenation. -/
def add (p q : MPoly) : MPoly := p ++ q

/-- Negation. -/
def neg (p : MPoly) : MPoly := p.map fun m => (-m.1, m.2)

/-- Difference. -/
def sub (p q : MPoly) : MPoly := add p (neg q)

/-- Product: all pairwise products of monomials. -/
def mul (p q : MPoly) : MPoly :=
  p.flatMap fun a => q.map fun b => (a.1 * b.1, addExp a.2 b.2)

/-- The empty polynomial evaluates to zero. -/
@[simp] theorem eval_nil (y : ℕ → R) : eval y [] = 0 := rfl

/-- A constant polynomial evaluates to its constant. -/
@[simp] theorem eval_const (y : ℕ → R) (c : ℤ) : eval y (const c) = c := by
  simp [eval, const]

/-- Evaluation of polynomials is additive. -/
@[simp] theorem eval_add (y : ℕ → R) (p q : MPoly) : eval y (add p q) = eval y p + eval y q := by
  simp [eval, add]

/-- Evaluation of polynomials commutes with negation. -/
@[simp] theorem eval_neg (y : ℕ → R) (p : MPoly) : eval y (neg p) = - eval y p := by
  induction p with
  | nil => simp [eval, neg]
  | cons m p ih =>
    simp only [eval, neg, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- Evaluation of polynomials commutes with subtraction. -/
@[simp] theorem eval_sub (y : ℕ → R) (p q : MPoly) : eval y (sub p q) = eval y p - eval y q := by
  simp [sub, sub_eq_add_neg]

/-- Evaluation of polynomials is multiplicative. -/
@[simp] theorem eval_mul (y : ℕ → R) (p q : MPoly) : eval y (mul p q) = eval y p * eval y q := by
  induction p with
  | nil => simp [eval, mul]
  | cons a p ih =>
    simp only [eval, mul, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, monoEval_addExp]
    push_cast; ring

/-- The monomial of the `i`-th variable evaluates to `y i`. -/
theorem monoEval_var (y : ℕ → R) (i : ℕ) : monoEval y (List.replicate i 0 ++ [1]) = y i := by
  induction i generalizing y with
  | zero => simp [monoEval]
  | succ i ih => simp [List.replicate_succ, monoEval, ih]

/-- The `i`-th variable evaluates to `y i`. -/
@[simp] theorem eval_var (y : ℕ → R) (i : ℕ) : eval y (var i) = y i := by
  simp [eval, var, monoEval_var]

/-- The exponent of variable `0`. -/
def deg0 (m : Mono) : ℕ := m.2.headD 0

/-- The monomials of exponent `k` in variable `0`, with that variable removed. -/
def slice (p : MPoly) (k : ℕ) : MPoly :=
  (p.filter fun m => deg0 m == k).map fun m => (m.1, m.2.tail)

/-- The largest exponent of variable `0`. -/
def maxDeg0 (p : MPoly) : ℕ := (p.map deg0).foldl max 0

/-- `p` as a polynomial in variable `0`: its coefficient list. -/
def coeffs (p : MPoly) : List MPoly := (List.range (maxDeg0 p + 1)).map (slice p)

/-- The start of a fold of `max` is at most its result. -/
theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact le_trans (le_max_left a b) (ih _)

/-- Every member of a list is at most its left-fold maximum from any start. -/
theorem mem_le_foldl_max (l : List ℕ) (a b : ℕ) (h : b ∈ l) : b ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a b) (le_foldl_max l _)
    · exact ih _ h

/-- The first-variable degree of every monomial is at most the largest one. -/
theorem deg0_le_maxDeg0 (p : MPoly) (m : Mono) (hm : m ∈ p) : deg0 m ≤ maxDeg0 p :=
  mem_le_foldl_max _ 0 _ (List.mem_map.2 ⟨m, hm, rfl⟩)

/-- The sum over a range of a function supported at `j < N` is its value at `j`. -/
theorem sum_range_ite_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j N : ℕ) (h : j < N) :
    ((List.range N).map fun k => if k = j then f k else 0).sum = f j := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.sum_range_succ]
    by_cases hj : j < N
    · rw [ih hj, ite_eq_right (by omega), add_zero]
    · obtain rfl : j = N := by omega
      rw [ite_eq_left rfl, List.sum_eq_zero, zero_add]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      rw [ite_eq_right (by omega)]

/-- **Coefficient extraction**: `p (x, y)` is the polynomial with coefficients
`coeffs p` evaluated at `y`, taken at `x`. -/
theorem eval_coeffs (x : R) (y : ℕ → R) (p : MPoly) :
    eval (scons x y) p =
      (((List.range (maxDeg0 p + 1)).map fun k => eval y (slice p k) * x ^ k).sum) := by
  induction p with
  | nil => simp [eval, slice]
  | cons m p ih =>
    have hm : deg0 m ≤ maxDeg0 (m :: p) := deg0_le_maxDeg0 _ m (by simp)
    have hp : maxDeg0 p ≤ maxDeg0 (m :: p) := by
      simp only [maxDeg0, List.map_cons, List.foldl_cons]
      have := le_foldl_max (p.map deg0) (max 0 (deg0 m))
      have h2 : (p.map deg0).foldl max 0 ≤ (p.map deg0).foldl max (max 0 (deg0 m)) := by
        clear ih hm this
        generalize p.map deg0 = l
        induction l generalizing m with
        | nil => simp
        | cons b l ih2 =>
          simp only [List.foldl_cons]
          have key : ∀ (l : List ℕ) (a a' : ℕ), a ≤ a' → l.foldl max a ≤ l.foldl max a' := by
            intro l
            induction l with
            | nil => simp
            | cons c l ihl => intro a a' h; exact ihl _ _ (max_le_max h le_rfl)
          exact key l _ _ (max_le_max (Nat.zero_le _) le_rfl)
      exact h2
    -- extend the range for `p`
    have hext : ∀ N, maxDeg0 p + 1 ≤ N →
        eval (scons x y) p = ((List.range N).map fun k => eval y (slice p k) * x ^ k).sum := by
      intro N hN
      rw [ih]
      obtain ⟨d, rfl⟩ : ∃ d, N = maxDeg0 p + 1 + d := ⟨N - (maxDeg0 p + 1), by omega⟩
      rw [@List.range_add (maxDeg0 p + 1) d, List.map_append, List.sum_append]
      suffices h : ((List.map (fun x => maxDeg0 p + 1 + x) (List.range d)).map
          fun k => eval y (slice p k) * x ^ k).sum = 0 by rw [h, add_zero]
      rw [List.sum_eq_zero]
      intro a ha
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at ha
      obtain ⟨j, -, rfl⟩ := ha
      have : slice p (maxDeg0 p + 1 + j) = [] := by
        simp only [slice, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        intro m' hm' heq
        have := deg0_le_maxDeg0 p m' hm'
        omega
      simp [this]
    rw [show (m :: p : MPoly) = [m] ++ p from rfl] at *
    have e1 : eval (scons x y) ([m] ++ p) = eval (scons x y) [m] + eval (scons x y) p := by
      simp [eval]
    rw [e1, hext (maxDeg0 ([m] ++ p) + 1) (by omega)]
    have e2 : ∀ k, slice ([m] ++ p) k = slice [m] k ++ slice p k := by
      intro k; simp only [slice, List.filter_append, List.map_append]
    simp only [e2]
    have e3 : ∀ k, eval y (slice [m] k ++ slice p k) = eval y (slice [m] k) + eval y (slice p k) := by
      intro k; simp [eval]
    simp only [e3, add_mul, List.sum_map_add]
    congr 1
    -- the single monomial
    have hs : ∀ k, eval y (slice [m] k) * x ^ k =
        if k = deg0 m then (m.1 : R) * monoEval y m.2.tail * x ^ k else 0 := by
      intro k
      by_cases hk : k = deg0 m
      · subst hk; simp [eval, slice]
      · have : slice [m] k = [] := by
          simp only [slice, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_singleton,
            beq_iff_eq, forall_eq]
          exact fun h => hk h.symm
        simp [this, hk]
    simp only [hs]
    rw [sum_range_ite_eq _ _ _ (by omega)]
    simp [eval, monoEval_scons, deg0]; ring

end Eval

end MPoly

/-- A fraction of two multivariate polynomials. -/
abbrev Frac := MPoly × MPoly

namespace Frac

open MPoly

section Field

variable {R : Type*} [Field R]

/-- The value of a fraction. -/
def ev (y : ℕ → R) (c : Frac) : R := eval y c.1 / eval y c.2

/-- The denominator does not vanish. -/
def Good (y : ℕ → R) (c : Frac) : Prop := eval y c.2 ≠ 0

/-- `0`. -/
def zero : Frac := ([], const 1)
/-- `1`. -/
def one : Frac := (const 1, const 1)
/-- An integer. -/
def ofInt (c : ℤ) : Frac := (const c, const 1)
/-- A polynomial. -/
def ofMP (p : MPoly) : Frac := (p, const 1)

/-- Sum. -/
def add (a b : Frac) : Frac := (MPoly.add (mul a.1 b.2) (mul b.1 a.2), mul a.2 b.2)
/-- Product. -/
def mul (a b : Frac) : Frac := (MPoly.mul a.1 b.1, MPoly.mul a.2 b.2)
/-- Negation. -/
def neg (a : Frac) : Frac := (MPoly.neg a.1, a.2)
/-- Difference. -/
def sub (a b : Frac) : Frac := add a (neg b)
/-- Inverse: swap numerator and denominator.  Good when the value is nonzero. -/
def inv (a : Frac) : Frac := (a.2, a.1)

/-- The zero fraction is well defined. -/
@[simp] theorem good_zero (y : ℕ → R) : Good y zero := by simp [Good, zero]
/-- The fraction one is well defined. -/
@[simp] theorem good_one (y : ℕ → R) : Good y one := by simp [Good, one]
/-- Every integer fraction is well defined. -/
@[simp] theorem good_ofInt (y : ℕ → R) (c : ℤ) : Good y (ofInt c) := by simp [Good, ofInt]
/-- Every polynomial, as a fraction, is well defined. -/
@[simp] theorem good_ofMP (y : ℕ → R) (p : MPoly) : Good y (ofMP p) := by simp [Good, ofMP]
/-- The zero fraction has value zero. -/
@[simp] theorem ev_zero (y : ℕ → R) : ev y zero = 0 := by simp [ev, zero]
/-- The fraction one evaluates to one. -/
@[simp] theorem ev_one (y : ℕ → R) : ev y one = 1 := by simp [ev, one]
/-- An integer fraction has the integer as value. -/
@[simp] theorem ev_ofInt (y : ℕ → R) (c : ℤ) : ev y (ofInt c) = c := by simp [ev, ofInt]
/-- A polynomial as a fraction evaluates to the polynomial. -/
@[simp] theorem ev_ofMP (y : ℕ → R) (p : MPoly) : ev y (ofMP p) = eval y p := by
  simp [ev, ofMP]

variable {y : ℕ → R} {a b : Frac}

/-- Sums of well-defined fractions are well defined. -/
theorem Good.add (ha : Good y a) (hb : Good y b) : Good y (add a b) := by
  simp only [Good, Frac.add, MPoly.eval_mul] at *; exact mul_ne_zero ha hb

/-- Products of well-defined fractions are well defined. -/
theorem Good.mul (ha : Good y a) (hb : Good y b) : Good y (mul a b) := by
  simp only [Good, Frac.mul, MPoly.eval_mul] at *; exact mul_ne_zero ha hb

/-- Negatives of well-defined fractions are well defined. -/
theorem Good.neg (ha : Good y a) : Good y (neg a) := ha

/-- Differences of well-defined fractions are well defined. -/
theorem Good.sub (ha : Good y a) (hb : Good y b) : Good y (sub a b) := ha.add hb.neg

/-- The inverse of a fraction of nonzero value is well defined. -/
theorem Good.inv (hv : ev y a ≠ 0) : Good y (inv a) := by
  simp only [Good, ev, Frac.inv, ne_eq, div_eq_zero_iff, not_or] at *; exact hv.1

/-- The value of a sum of well-defined fractions is the sum of the values. -/
theorem ev_add (ha : Good y a) (hb : Good y b) : ev y (add a b) = ev y a + ev y b := by
  simp only [ev, Frac.add, MPoly.eval_add, MPoly.eval_mul]
  unfold Good at ha hb
  field_simp

/-- The value of a product of fractions is the product of the values. -/
theorem ev_mul : ev y (mul a b) = ev y a * ev y b := by
  simp only [ev, Frac.mul, MPoly.eval_mul]
  rw [mul_div_mul_comm]

/-- The value of a negated fraction is the negated value. -/
theorem ev_neg : ev y (neg a) = - ev y a := by
  simp [ev, Frac.neg, neg_div]

/-- The value of a difference of well-defined fractions is the difference of the values. -/
theorem ev_sub (ha : Good y a) (hb : Good y b) : ev y (sub a b) = ev y a - ev y b := by
  rw [sub, ev_add ha hb.neg, ev_neg, sub_eq_add_neg]

/-- The value of an inverted fraction is the inverse value. -/
theorem ev_inv : ev y (inv a) = (ev y a)⁻¹ := by
  simp [ev, Frac.inv]

/-- A well-defined fraction has value zero exactly when its numerator vanishes. -/
theorem ev_eq_zero_iff (ha : Good y a) : ev y a = 0 ↔ eval y a.1 = 0 := by
  simp only [ev, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right ha, Or.inl⟩

end Field

/-- The sign of a well-defined real fraction is the sign of numerator times denominator. -/
theorem sign_ev {y : ℕ → ℝ} {a : Frac} (ha : Good y a) :
    SignType.sign (ev y a) = SignType.sign (eval y a.1 * eval y a.2) := by
  rw [ev, div_eq_mul_inv, sign_mul, sign_mul]
  congr 1
  rcases lt_trichotomy (eval y a.2) 0 with h | h | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · exact absurd h ha
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

/-- A sum of fractions. -/
def sum (l : List Frac) : Frac := l.foldr add zero

/-- A sum of well-defined fractions is well defined and its value is the sum of the values. -/
theorem good_sum {R : Type*} [Field R] {y : ℕ → R} (l : List Frac) (h : ∀ c ∈ l, Good y c) :
    Good y (sum l) ∧ ev y (sum l) = (l.map (ev y)).sum := by
  induction l with
  | nil => simp [sum]
  | cons c l ih =>
    have hc := h c (by simp)
    obtain ⟨h1, h2⟩ := ih fun d hd => h d (by simp [hd])
    refine ⟨hc.add h1, ?_⟩
    simp only [sum, List.foldr_cons] at h1 h2 ⊢
    rw [ev_add hc h1, h2]
    simp

end Frac

end SymPlGH.Decision.RealTest
