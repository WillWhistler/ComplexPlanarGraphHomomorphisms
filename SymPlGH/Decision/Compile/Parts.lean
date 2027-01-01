module

public import SymPlGH.Decision.Compile.Symbolic

/-!
# Formulas for equalities and listed memberships of symbolic matrices

Theorem 45.2: for a computed basis, membership is imposed by
quantified coefficients. `eqF r c S T` says that two symbolic matrices agree
in the box `r × c` (`holds_eqF`); `memF r c S Ts` says that `S` is a
combination of the matrices `Ts` in that box, quantifying the real and
imaginary parts of the coefficients in front (`holds_memF`). `andF` is the
conjunction of a list of formulas (`holds_andF`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

/-- The conjunction of a list of formulas. -/
def andF (l : List RFormula) : RFormula := l.foldr .and .tt

/-- A conjunction of formulas holds exactly when every formula holds. -/
theorem holds_andF (l : List RFormula) (y : ℕ → ℝ) :
    (andF l).Holds y ↔ ∀ φ ∈ l, φ.Holds y := by
  induction l with
  | nil => simp [andF, RFormula.Holds]
  | cons φ l ih => simp only [andF, List.foldr_cons, RFormula.Holds] at ih ⊢; simp [ih]

/-- Equality in the box `r × c`. -/
def eqF (r c : ℕ) (S T : SM) : RFormula := conjF (eqS r c S T)

/-- The equality formula of two symbolic matrices holds exactly when their values have equal `r ×
    c` boxes. -/
theorem holds_eqF (r c : ℕ) (S T : SM) (y : ℕ → ℝ) :
    (eqF r c S T).Holds y ↔ fbox r c (SM.eval y S) = fbox r c (SM.eval y T) := by
  rw [eqF, holds_conjF, holds_eqS]

/-- The sum of a list of symbolic matrices in the box `r × c`. -/
def sumS (r c : ℕ) (l : List SM) : SM := l.foldr (addS r c) []

/-- The symbolic sum of a list of matrices evaluates to the box of the sum of the values. -/
theorem eval_sumS (y : ℕ → ℝ) (r c : ℕ) (l : List SM) :
    SM.eval y (sumS r c l) = fbox r c (l.map (SM.eval y)).sum := by
  induction l with
  | nil => funext i j; simp [sumS, eval_nil, fbox]
  | cons a l ih =>
    simp only [sumS, List.foldr_cons] at ih ⊢
    rw [eval_addS, ih, List.map_cons, List.sum_cons]
    funext i j; simp only [fbox, Pi.add_apply]; split_ifs <;> simp

/-- The combination `Σ_t x_t T_t` with the complex unknowns `x_t` (variables
`2t`, `2t + 1`), the matrices `Ts` shifted past them. -/
def combS (r c : ℕ) (Ts : List SM) : SM :=
  sumS r c ((List.range Ts.length).map fun t =>
    scaleS r c (CP.var t) (shiftS r c (2 * Ts.length) (Ts.getD t [])))

/-- `S` is a combination of `Ts` in the box `r × c`. -/
def memF (r c : ℕ) (S : SM) (Ts : List SM) : RFormula :=
  exN (2 * Ts.length) (eqF r c (shiftS r c (2 * Ts.length) S) (combS r c Ts))

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range_map' {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- Boxing commutes with finite sums. -/
theorem fbox_sum (r c : ℕ) {ι : Type*} (s : Finset ι) (f : ι → FM) :
    fbox r c (∑ t ∈ s, f t) = ∑ t ∈ s, fbox r c (f t) := by
  funext i j; simp only [fbox, Finset.sum_apply]; split_ifs <;> simp

/-- Boxing commutes with scalars. -/
theorem fbox_smul (r c : ℕ) (a : ℂ) (F : FM) : fbox r c (a • F) = a • fbox r c F := by
  funext i j; simp only [fbox, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Boxing twice at the same size is boxing once. -/
theorem fbox_fbox' (r c : ℕ) (F : FM) : fbox r c (fbox r c F) = fbox r c F := by
  funext i j; simp only [fbox]; split_ifs <;> rfl

/-- The membership formula holds exactly when the box of the value of `S` is a linear combination
    of the boxes of the values of the `Ts`. -/
theorem holds_memF (r c : ℕ) (S : SM) (Ts : List SM) (y : ℕ → ℝ) :
    (memF r c S Ts).Holds y ↔ ∃ x : ℕ → ℂ,
      fbox r c (SM.eval y S) = ∑ t ∈ range Ts.length, x t • fbox r c (SM.eval y (Ts.getD t [])) := by
  rw [memF, holds_exN]
  have key : ∀ L : List ℝ, L.length = 2 * Ts.length →
      ((eqF r c (shiftS r c (2 * Ts.length) S) (combS r c Ts)).Holds (prepend L y) ↔
        fbox r c (SM.eval y S) = ∑ t ∈ range Ts.length,
          CP.unknown (prepend L y) t • fbox r c (SM.eval y (Ts.getD t []))) := by
    intro L hL
    rw [holds_eqF, ← hL, eval_shiftS, combS, eval_sumS, fbox_fbox', fbox_fbox', List.map_map,
      list_sum_range_map', fbox_sum]
    refine Eq.congr_right (Finset.sum_congr rfl fun t _ => ?_)
    simp only [Function.comp_apply, eval_scaleS, CP.eval_var, fbox_smul, fbox_fbox']
    rw [← hL, eval_shiftS, fbox_fbox']
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨_, (key L hL).1 h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨L, hL, hu⟩ := exists_reals (fun t : Fin Ts.length => x t)
    refine ⟨L, hL, (key L hL).2 ?_⟩
    rw [hx]
    exact Finset.sum_congr rfl fun t ht => by rw [hu y ⟨t, Finset.mem_range.1 ht⟩]

end SymPlGH.Decision.Compile
