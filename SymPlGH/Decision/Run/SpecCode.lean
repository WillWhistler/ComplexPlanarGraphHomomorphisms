module

public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Decision.Arithmetic.SpecRel

/-!
# Products of powers and polynomial values on fractions

Lemma 18.4 and Section 40 (exact arithmetic). The specialization step
computes with the entries of a sheet code as fractions of complex
polynomials (`NumC`). This file gives the operations it needs, each with its
value and the nonvanishing of its denominator:

* `NumC.npow`, `NumC.zpow`: powers with natural and integer exponents;
* `NumC.prodRange n f = ∏_{i < n} (f i).1 ^ (f i).2`;
* `NumC.horner cs w`: the value at `w` of the polynomial with coefficient
  list `cs`;
* `cauchy_bound`: every root of the monic integer polynomial
  `X^d + ∑_{i<d} cᵢ X^i` has modulus at most `1 + ∑ |cᵢ|`, so the bound
  `M` of Section 40 is read from the coefficients;
* the entries of a code as one list, `SheetCode.z c i` for
  `i = x · cols + y`.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest

namespace NumC

variable (y : ℕ → ℝ)

/-- The fraction `1`. -/
def one : NumC := (CP.int 1, CP.int 1)

/-- The integer `z` as a fraction. -/
def ofInt (z : ℤ) : NumC := (CP.int z, CP.int 1)

/-- An integer described number has the integer as value. -/
@[simp] theorem val_ofInt (z : ℤ) : val y (ofInt z) = z := by simp [val, ofInt]

/-- Every integer described number is well defined. -/
theorem good_ofInt (z : ℤ) : Good y (ofInt z) := by simp [Good, ofInt]

/-- The described number one has value one. -/
@[simp] theorem val_one : val y one = 1 := by simp [val, one]

/-- The described number one is well defined. -/
theorem good_one : Good y one := by simp [Good, one]

/-- `a ^ k`. -/
def npow (a : NumC) (k : ℕ) : NumC := (List.range k).foldl (fun acc _ => mul acc a) one

/-- The power `a^(k+1)` of a described number is `a^k · a`. -/
theorem npow_succ (a : NumC) (k : ℕ) : npow a (k + 1) = mul (npow a k) a := by
  simp [npow, List.range_succ, List.foldl_append]

/-- The value of a power of a described number is the power of the value. -/
@[simp] theorem val_npow (a : NumC) (k : ℕ) : val y (npow a k) = val y a ^ k := by
  induction k with
  | zero => simp [npow]
  | succ k ih => rw [npow_succ, val_mul, ih, pow_succ]

/-- Powers of well-defined described numbers are well defined. -/
theorem good_npow {a : NumC} (ha : Good y a) (k : ℕ) : Good y (npow a k) := by
  induction k with
  | zero => exact good_one y
  | succ k ih => rw [npow_succ]; exact good_mul y ih ha

/-- `a ^ e` for an integer `e`, through the inverse for negative `e`. -/
def zpow (a : NumC) (e : ℤ) : NumC := if 0 ≤ e then npow a e.natAbs else npow (inv a) e.natAbs

/-- The value of an integer power code is the integer power of the value. -/
@[simp] theorem val_zpow (a : NumC) (e : ℤ) : val y (zpow a e) = val y a ^ e := by
  unfold zpow
  split_ifs with h
  · rw [val_npow, ← zpow_natCast, Int.natAbs_of_nonneg h]
  · rw [val_npow, val_inv, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega

/-- An integer power of a defined nonzero code is defined. -/
theorem good_zpow {a : NumC} (ha : Good y a) (hne : val y a ≠ 0) (e : ℤ) :
    Good y (zpow a e) := by
  unfold zpow
  split_ifs
  · exact good_npow y ha _
  · exact good_npow y (good_inv y hne) _

/-- `∏_{i < n} (f i).1 ^ (f i).2`. -/
def prodRange (n : ℕ) (f : ℕ → NumC × ℤ) : NumC :=
  (List.range n).foldl (fun acc i => mul acc (zpow (f i).1 (f i).2)) one

/-- The product code over `n + 1` factors is the product over `n` times the last power. -/
theorem prodRange_succ (n : ℕ) (f : ℕ → NumC × ℤ) :
    prodRange (n + 1) f = mul (prodRange n f) (zpow (f n).1 (f n).2) := by
  simp [prodRange, List.range_succ, List.foldl_append]

/-- The value of a product of integer powers of described numbers is the product of the powers of
    the values. -/
theorem val_prodRange (n : ℕ) (f : ℕ → NumC × ℤ) :
    val y (prodRange n f) = ∏ i ∈ Finset.range n, val y (f i).1 ^ (f i).2 := by
  induction n with
  | zero => simp [prodRange]
  | succ n ih => rw [prodRange_succ, val_mul, ih, val_zpow, Finset.prod_range_succ]

/-- A product of integer powers of well-defined described numbers of nonzero value is well defined. -/
theorem good_prodRange (n : ℕ) (f : ℕ → NumC × ℤ)
    (h : ∀ i < n, Good y (f i).1 ∧ val y (f i).1 ≠ 0) : Good y (prodRange n f) := by
  induction n with
  | zero => exact good_one y
  | succ n ih =>
    rw [prodRange_succ]
    exact good_mul y (ih fun i hi => h i (by omega))
      (good_zpow y (h n (by omega)).1 (h n (by omega)).2 _)

/-- The value at `w` of the polynomial `∑ cs_i X^i`. -/
def horner (cs : List ℤ) (w : NumC) : NumC :=
  cs.foldr (fun c acc => add (ofInt c) (mul w acc)) (ofInt 0)

/-- The Horner code of an integer list at a defined code is defined and has the polynomial value. -/
theorem horner_spec {w : NumC} (hw : Good y w) (cs : List ℤ) :
    Good y (horner cs w) ∧
      val y (horner cs w) = ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℂ) * val y w ^ i := by
  induction cs with
  | nil => exact ⟨good_ofInt y 0, by simp [horner]⟩
  | cons c cs ih =>
    have e : horner (c :: cs) w = add (ofInt c) (mul w (horner cs w)) := rfl
    rw [e]
    refine ⟨good_add y (good_ofInt y c) (good_mul y hw ih.1), ?_⟩
    rw [val_add y (good_ofInt y c) (good_mul y hw ih.1), val_mul, ih.2, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, val_ofInt, pow_succ]
    rw [add_comm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end NumC

/-! ### Monic integer polynomials from their lower coefficients -/

open Polynomial in
/-- The monic polynomial `X^d + ∑_{i<d} cs_i X^i`, `d` the length of `cs`. -/
noncomputable def monicOf (cs : List ℤ) : ℤ[X] :=
  X ^ cs.length + ∑ i ∈ Finset.range cs.length, C (cs.getD i 0) * X ^ i

open Polynomial in
/-- The polynomial `monicOf cs` is monic. -/
theorem monicOf_monic (cs : List ℤ) : (monicOf cs).Monic := by
  unfold monicOf
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hi

open Polynomial in
/-- The monic polynomial of a coefficient list evaluates to `w^n` plus the lower terms. -/
theorem aeval_monicOf (cs : List ℤ) (w : ℂ) :
    aeval w (monicOf cs) = w ^ cs.length + ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℂ) * w ^ i := by
  simp [monicOf, map_sum]

open Polynomial in
/-- Every monic polynomial is `monicOf` of its lower coefficients. -/
theorem monicOf_coeffs {f : ℤ[X]} (hf : f.Monic) :
    monicOf ((List.range f.natDegree).map f.coeff) = f := by
  conv_rhs => rw [hf.as_sum]
  unfold monicOf
  simp only [List.length_map, List.length_range]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Horner evaluation of a monic coefficient list at a well-defined number is well defined with the
    polynomial value. -/
theorem val_horner_monic (y : ℕ → ℝ) {w : NumC} (hw : NumC.Good y w) (cs : List ℤ) :
    NumC.Good y (NumC.horner (cs ++ [1]) w) ∧
      NumC.val y (NumC.horner (cs ++ [1]) w) = Polynomial.aeval (NumC.val y w) (monicOf cs) := by
  obtain ⟨g, v⟩ := NumC.horner_spec y hw (cs ++ [1])
  refine ⟨g, ?_⟩
  rw [v, aeval_monicOf, List.length_append, List.length_singleton, Finset.sum_range_succ,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  simp only [List.getD_cons_zero, Int.cast_one, one_mul]
  rw [add_comm]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]

/-- The Cauchy bound `1 + ∑ |cs_i|`. -/
def cauchy (cs : List ℤ) : ℕ := 1 + (cs.map Int.natAbs).sum

/-- The sum of the absolute coefficients over the range is the sum of the absolute values. -/
theorem sum_natAbs_getD (cs : List ℤ) :
    ∑ i ∈ Finset.range cs.length, ((cs.getD i 0).natAbs : ℝ) = ((cs.map Int.natAbs).sum : ℕ) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; push_cast; ring

/-- **Cauchy's bound** for the roots of a monic integer polynomial. -/
theorem cauchy_bound (cs : List ℤ) (w : ℂ) (hw : Polynomial.aeval w (monicOf cs) = 0) :
    ‖w‖ ≤ cauchy cs := by
  rw [aeval_monicOf] at hw
  set S : ℝ := ∑ i ∈ Finset.range cs.length, ((cs.getD i 0).natAbs : ℝ)
  have hS : (cauchy cs : ℝ) = 1 + S := by
    rw [cauchy, Nat.cast_add, Nat.cast_one, ← sum_natAbs_getD]
  rw [hS]
  by_cases h1 : ‖w‖ ≤ 1
  · have : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  push Not at h1
  have hd : cs.length ≠ 0 := by
    intro h0
    rw [h0] at hw
    simp at hw
  obtain ⟨d, hd'⟩ : ∃ d, cs.length = d + 1 := ⟨cs.length - 1, by omega⟩
  have key : ‖w‖ ^ cs.length ≤ S * ‖w‖ ^ d := by
    have e : w ^ cs.length = -∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℂ) * w ^ i := by
      linear_combination hw
    have := congrArg norm e
    rw [norm_neg, norm_pow] at this
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d := by have := Finset.mem_range.1 hi; omega
    refine mul_le_mul ?_ (pow_le_pow_right₀ h1.le hi') (by positivity) (by positivity)
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < ‖w‖ ^ d := by positivity
  rw [hd', pow_succ] at key
  have k2 : ‖w‖ ^ d * ‖w‖ ≤ ‖w‖ ^ d * S := by rw [mul_comm (‖w‖ ^ d) S]; exact key
  have := le_of_mul_le_mul_left k2 hpos
  linarith

/-! ### The entries of a code as one list -/

namespace SheetCode

/-- The number of entries. -/
def size (c : SheetCode) : ℕ := c.rows * c.cols

/-- The entry of index `i = x · cols + y`. -/
def z (c : SheetCode) (i : ℕ) : NumC := c.entry (i / c.cols) (i % c.cols)

end SheetCode

end SymPlGH.Decision.Run
