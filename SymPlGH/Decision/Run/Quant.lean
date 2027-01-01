module

public import SymPlGH.Decision.Run.SpecCode

/-!
# Existential sentences over described numbers

Lemma 17.29: finite real tests may quantify over finitely many
further numbers. Here the quantified numbers come first: the sentence
`exC m as` says that `m` complex numbers exist (real variables `0 … 2m-1`)
satisfying the atoms `as`, in which the given numbers are the variables from
`2m` on. Shifting a polynomial by `k` variables (`MPoly.shift`) moves its
variables past the quantified ones (`eval_prepend_shift`), so that a fraction
built from a code, shifted by `2m`, keeps its value (`NumC.val_shift`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest

namespace MPoly

/-- Rename every variable `i` to `i + k`. -/
def shift (k : ℕ) (p : MPoly) : MPoly := p.map fun m => (m.1, List.replicate k 0 ++ m.2)

/-- A monomial with `k` leading zero exponents evaluates at the shifted variables. -/
theorem monoEval_replicate (y : ℕ → ℝ) : ∀ (k : ℕ) (e : List ℕ),
    MPoly.monoEval y (List.replicate k 0 ++ e) = MPoly.monoEval (fun i => y (i + k)) e
  | 0, e => by simp
  | k + 1, e => by
    rw [List.replicate_succ, List.cons_append, MPoly.monoEval, pow_zero, one_mul,
      monoEval_replicate _ k e]
    simp only [Nat.add_assoc]

/-- Shifting the variables of a polynomial by `k` evaluates it at the shifted assignment. -/
theorem eval_shift (y : ℕ → ℝ) (k : ℕ) (p : MPoly) :
    MPoly.eval y (shift k p) = MPoly.eval (fun i => y (i + k)) p := by
  simp only [MPoly.eval, shift, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [monoEval_replicate]

end MPoly

/-- Prepending `L` shifts the variables by its length. -/
theorem prepend_add (L : List ℝ) (y : ℕ → ℝ) (i : ℕ) : prepend L y (i + L.length) = y i := by
  simp [prepend]

/-- After prepending `L`, the polynomial shifted by `|L|` evaluates to its original value. -/
theorem eval_prepend_shift (L : List ℝ) (y : ℕ → ℝ) (p : MPoly) :
    MPoly.eval (prepend L y) (MPoly.shift L.length p) = MPoly.eval y p := by
  rw [MPoly.eval_shift]
  congr 1
  funext i
  exact prepend_add L y i

namespace CP

/-- Shift both parts. -/
def shift (k : ℕ) (p : CP) : CP := (MPoly.shift k p.1, MPoly.shift k p.2)

/-- After prepending `L`, the complex polynomial shifted by `|L|` evaluates to its original value. -/
theorem eval_prepend_shift (L : List ℝ) (y : ℕ → ℝ) (p : CP) :
    CP.eval (prepend L y) (shift L.length p) = CP.eval y p := by
  simp [CP.eval, shift, Run.eval_prepend_shift]

end CP

namespace NumC

/-- Shift a fraction. -/
def shift (k : ℕ) (a : NumC) : NumC := (CP.shift k a.1, CP.shift k a.2)

/-- After prepending `L`, the described number shifted by `|L|` has its original value. -/
theorem val_shift (L : List ℝ) (y : ℕ → ℝ) (a : NumC) :
    val (prepend L y) (shift L.length a) = val y a := by
  simp [val, shift, CP.eval_prepend_shift]

/-- After prepending `L`, the described number shifted by `|L|` is well defined exactly when the
    original is. -/
theorem good_shift (L : List ℝ) (y : ℕ → ℝ) (a : NumC) :
    Good (prepend L y) (shift L.length a) ↔ Good y a := by
  simp [Good, shift, CP.eval_prepend_shift]

/-- The complex unknown `j` as a fraction. -/
def var (j : ℕ) : NumC := (CP.var j, CP.int 1)

/-- Every variable, as a described number, is well defined. -/
theorem good_var (y : ℕ → ℝ) (j : ℕ) : Good y (var j) := by simp [Good, var]

/-- The variable `j`, as a described number, has value the `j`-th complex unknown. -/
@[simp] theorem val_var (y : ℕ → ℝ) (j : ℕ) : val y (var j) = CP.unknown y j := by
  simp [val, var]

end NumC

/-- `m` complex unknowns satisfying the atoms. -/
def exC (m : ℕ) (as : List Atom) : RFormula := exN (2 * m) (conjF as)

/-- The formula `exC m as` holds exactly when the atoms hold after prepending some `2m` reals. -/
theorem holds_exC (m : ℕ) (as : List Atom) (y : ℕ → ℝ) :
    (exC m as).Holds y ↔ ∃ L : List ℝ, L.length = 2 * m ∧ ∀ a ∈ as, Atom.Holds (prepend L y) a := by
  rw [exC, holds_exN]
  simp only [holds_conjF]

/-- The code of `exC m as` is the existential code over `2m` variables of the conjunction code. -/
theorem code_exC (m : ℕ) (as : List Atom) : (exC m as).code = exTokens (2 * m) (conjCode as) := by
  rw [exC, code_exN, code_conjF]

/-- The complex unknown `j` within the prepended list is read from its two real entries. -/
theorem unknown_prepend_lt (L : List ℝ) (y : ℕ → ℝ) (j : ℕ) (h : 2 * j + 1 < L.length) :
    CP.unknown (prepend L y) j = ⟨L[2 * j], L[2 * j + 1]⟩ := by
  simp [CP.unknown, prepend, h, show 2 * j < L.length by omega]

/-- Every vector of complex numbers is the vector of unknowns of some reals. -/
theorem exists_reals {m : ℕ} (u : Fin m → ℂ) : ∃ L : List ℝ, L.length = 2 * m ∧
    ∀ (y : ℕ → ℝ) (j : Fin m), CP.unknown (prepend L y) j = u j := by
  let f : Fin (2 * m) → ℝ := fun i =>
    if (i : ℕ) % 2 = 0 then (u ⟨i / 2, by omega⟩).re else (u ⟨i / 2, by omega⟩).im
  refine ⟨List.ofFn f, by simp, fun y j => ?_⟩
  rw [unknown_prepend_lt _ _ _ (by simp; omega)]
  apply Complex.ext
  · simp only [List.getElem_ofFn, f]
    have h1 : (2 * (j : ℕ)) % 2 = 0 := by omega
    have h2 : (2 * (j : ℕ)) / 2 = j := by omega
    simp [h1, h2]
  · simp only [List.getElem_ofFn, f]
    have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
    have h2 : (2 * (j : ℕ) + 1) / 2 = j := by omega
    simp [h1, h2]

end SymPlGH.Decision.Run
