module

public import SymPlGH.Decision.RealTest.WitnessSearch
public import Mathlib.Analysis.Complex.Basic

/-!
# Conjunctions, complex polynomials and tests on described numbers

Section 45 (sentences about real numbers), Lemma 45.3.

* `conjF as` is the conjunction of a list of atoms, with the explicit code
  `conjCode as` (`code_conjF`), true iff every atom holds (`holds_conjF`).
* `CP` is a complex polynomial with integer coefficients in the real
  variables `0, 1, 2, …`: a pair (real part, imaginary part) of `MPoly`s.
  The complex unknown `k` is `cvar k`, with real part variable `2k` and
  imaginary part variable `2k+1`. Sum, product, negation and conjugation
  commute with evaluation at a real environment (`CP.eval_mul`, …).
* `zeroAtoms p` says `p = 0` by two atoms (`holds_zeroAtoms`).
* `decide_described`: once descriptions `ds` of a list of reals `L` are known,
  the real solver decides any formula at `L`. Every exact test of the decision
  procedure on described numbers is an instance.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest

/-! ### Conjunctions of atoms -/

/-- The conjunction of a list of atoms, `((tt ∧ a₀) ∧ a₁) ∧ …`. -/
def conjF (as : List Atom) : RFormula :=
  as.foldl (fun φ a => .and φ (.atom a.1 a.2)) .tt

/-- The code of a conjunction. -/
def conjCode (as : List Atom) : List Token :=
  (1, noAtom) :: as.flatMap fun a => [((0 : ℕ), a), ((3 : ℕ), noAtom)]

private theorem code_foldl (as : List Atom) (φ : RFormula) :
    (as.foldl (fun φ a => .and φ (.atom a.1 a.2)) φ).code =
      φ.code ++ as.flatMap fun a => [((0 : ℕ), a), ((3 : ℕ), noAtom)] := by
  induction as generalizing φ with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    simp [RFormula.code]

/-- The code of the conjunction formula of atoms is the conjunction code of the atoms. -/
theorem code_conjF (as : List Atom) : (conjF as).code = conjCode as := by
  rw [conjF, code_foldl]; rfl

private theorem holds_foldl (as : List Atom) (φ : RFormula) (y : ℕ → ℝ) :
    (as.foldl (fun φ a => .and φ (.atom a.1 a.2)) φ).Holds y ↔
      φ.Holds y ∧ ∀ a ∈ as, Atom.Holds y a := by
  induction as generalizing φ with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih]
    simp only [RFormula.Holds, List.mem_cons, forall_eq_or_imp]
    (first | (clear * -; tauto) | tauto)

/-- The conjunction formula of atoms holds exactly when every atom holds. -/
theorem holds_conjF (as : List Atom) (y : ℕ → ℝ) :
    (conjF as).Holds y ↔ ∀ a ∈ as, Atom.Holds y a := by
  rw [conjF, holds_foldl]; simp [RFormula.Holds]

/-! ### Tests on described numbers -/

/-- Descriptions determine the reals they describe. -/
theorem forall₂_describes_unique {ds : List Iso} {L L' : List ℝ}
    (h : List.Forall₂ Describes ds L) (h' : List.Forall₂ Describes ds L') : L = L' := by
  induction h generalizing L' with
  | nil => cases h'; rfl
  | cons hd _ ih =>
    cases h' with
    | cons hd' tl' => rw [describes_unique hd hd', ih tl']

/-- **Exact tests on described numbers.** With descriptions `ds` of `L`, the
real solver decides the truth of any formula at `L`. -/
theorem decide_described {ds : List Iso} {L : List ℝ} (h : List.Forall₂ Describes ds L)
    (φ : RFormula) :
    decideTokens (describeTokens ds φ.code) = true ↔ φ.Holds (envOf L) := by
  rw [decideTokens_describeTokens]
  constructor
  · rintro ⟨L', h', hφ⟩
    rwa [forall₂_describes_unique h h']
  · intro hφ
    exact ⟨L, h, hφ⟩

/-! ### Complex polynomials -/

/-- A complex polynomial with integer coefficients in real variables: real
and imaginary parts. -/
abbrev CP := MPoly × MPoly

namespace CP

/-- Value at a real environment. -/
def eval (y : ℕ → ℝ) (p : CP) : ℂ := ⟨MPoly.eval y p.1, MPoly.eval y p.2⟩

/-- Sum. -/
def add (p q : CP) : CP := (MPoly.add p.1 q.1, MPoly.add p.2 q.2)

/-- Negation. -/
def neg (p : CP) : CP := (MPoly.neg p.1, MPoly.neg p.2)

/-- Difference. -/
def sub (p q : CP) : CP := add p (neg q)

/-- Product. -/
def mul (p q : CP) : CP :=
  (MPoly.sub (MPoly.mul p.1 q.1) (MPoly.mul p.2 q.2),
    MPoly.add (MPoly.mul p.1 q.2) (MPoly.mul p.2 q.1))

/-- Complex conjugate. -/
def conj (p : CP) : CP := (p.1, MPoly.neg p.2)

/-- The integer `z`. -/
def int (z : ℤ) : CP := (MPoly.const z, [])

/-- The complex unknown `k`: real part variable `2k`, imaginary part `2k+1`. -/
def var (k : ℕ) : CP := (MPoly.var (2 * k), MPoly.var (2 * k + 1))

/-- `∑ₖ aₖ · var k`. -/
def lin (as : List ℤ) : CP :=
  ((List.range as.length).map fun k => (as.getD k 0, List.replicate (2 * k) 0 ++ [1]),
    (List.range as.length).map fun k => (as.getD k 0, List.replicate (2 * k + 1) 0 ++ [1]))

variable (y : ℕ → ℝ)

/-- The program `add` evaluates to `p.eval y + q.eval y`. -/
@[simp] theorem eval_add (p q : CP) : (add p q).eval y = p.eval y + q.eval y := by
  apply Complex.ext <;> simp [eval, add]

/-- The program `neg` evaluates to `- p.eval y`. -/
@[simp] theorem eval_neg (p : CP) : (neg p).eval y = - p.eval y := by
  apply Complex.ext <;> simp [eval, neg]

/-- The program `sub` evaluates to `p.eval y - q.eval y`. -/
@[simp] theorem eval_sub (p q : CP) : (sub p q).eval y = p.eval y - q.eval y := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

/-- The program `mul` evaluates to `p.eval y * q.eval y`. -/
@[simp] theorem eval_mul (p q : CP) : (mul p q).eval y = p.eval y * q.eval y := by
  apply Complex.ext <;> simp [eval, mul]

/-- The program `conj` evaluates to `starRingEnd ℂ (p.eval y)`. -/
@[simp] theorem eval_conj (p : CP) : (conj p).eval y = starRingEnd ℂ (p.eval y) := by
  apply Complex.ext <;> simp [eval, conj]

/-- The program `int` evaluates to `z`. -/
@[simp] theorem eval_int (z : ℤ) : (int z).eval y = z := by
  apply Complex.ext <;> simp [eval, int]

/-- The value of the complex unknown `k`. -/
def unknown (k : ℕ) : ℂ := ⟨y (2 * k), y (2 * k + 1)⟩

/-- The monomial of the `j`-th variable evaluates to `y j`. -/
theorem monoEval_var (j : ℕ) : MPoly.monoEval y (List.replicate j 0 ++ [1]) = y j := by
  rw [monoEval_varPow, pow_one]

/-- The program `var` evaluates to `unknown y k`. -/
@[simp] theorem eval_var (k : ℕ) : (var k).eval y = unknown y k := by
  apply Complex.ext <;> simp [eval, var, unknown, MPoly.var, MPoly.eval, monoEval_var]

/-- The program `lin` evaluates to `∑ k ∈ Finset.range as.length, (as.getD k 0 : ℂ) * unknown y k`. -/
theorem eval_lin (as : List ℤ) :
    (lin as).eval y = ∑ k ∈ Finset.range as.length, (as.getD k 0 : ℂ) * unknown y k := by
  apply Complex.ext
  · simp only [eval, lin, MPoly.eval, List.map_map, Function.comp_def, monoEval_var]
    rw [Complex.re_sum, ← List.sum_toFinset _ List.nodup_range]
    · simp [unknown, List.toFinset_range]
  · simp only [eval, lin, MPoly.eval, List.map_map, Function.comp_def, monoEval_var]
    rw [Complex.im_sum, ← List.sum_toFinset _ List.nodup_range]
    · simp [unknown, List.toFinset_range]

end CP

/-- `p = 0`, as two atoms. -/
def zeroAtoms (p : CP) : List Atom := [(p.1, zeroC), (p.2, zeroC)]

/-- The zero atoms of a complex polynomial hold exactly when its value is zero. -/
theorem holds_zeroAtoms (y : ℕ → ℝ) (p : CP) :
    (∀ a ∈ zeroAtoms p, Atom.Holds y a) ↔ p.eval y = 0 := by
  simp only [zeroAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    holds_zeroC]
  constructor
  · rintro ⟨h1, h2⟩; exact Complex.ext h1 h2
  · intro h; exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩

end SymPlGH.Decision.Run
