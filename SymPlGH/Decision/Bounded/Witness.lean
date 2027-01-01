module

public import SymPlGH.Decision.Bounded.PolyTree
public import SymPlGH.Decision.Spaces.JointCarries
public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# The action of a unitary on word coordinates as polynomials

Lemma 43.8: some real or imaginary part of that equation is a polynomial of degree at most
`m_{a+1}` in `2n²` real coordinates. The real coordinates of an `n × n` matrix `u` are placed in `K`
variables by an injection `ι` of `Fin n × Fin n × Bool` (real and imaginary parts) into `Fin K`
(`coords`). The action `actR u W` of `u` on the coordinates of a word (`u` on a positive letter, `ū` on a
negative one, Kronecker products on products) is the evaluation of a matrix of polynomials with complex
coefficients in these variables (`map_polyAct`) whose entries have total degree at most the length of the word
(`totalDegree_polyAct_le`). For a vector `v` on a word, every coordinate of `actR u W * v - v` is the evaluation
of a polynomial of total degree at most `|W|` (`fixPoly`, `evalR_fixPoly`, `totalDegree_fixPoly_le`). The
evaluations hold at every point whose coordinates at the image of `ι` are those of `u` (`evalR_fixPoly_of`), so the
coordinates of several matrices can share one space of variables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open MvPolynomial SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Fibres
open scoped Matrix Kronecker

variable {n K : ℕ} (ι : Fin n × Fin n × Bool ↪ Fin K)

/-- The real and imaginary parts of the entries of a matrix. -/
def coordVal (u : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n × Bool → ℝ
  | (i, j, false) => (u i j).re
  | (i, j, true) => (u i j).im

/-- **The real coordinates of a matrix** in `K` variables. -/
def coords (u : Matrix (Fin n) (Fin n) ℂ) : Fin K → ℝ :=
  fun v => ∑ c, if ι c = v then coordVal u c else 0

/-- The polynomial of the entry `u i j`. -/
def polyEntry (i j : Fin n) : MvPolynomial (Fin K) ℂ := X (ι (i, j, false)) + C Complex.I * X (ι (i, j, true))

/-- The polynomial of the entry `ū i j`. -/
def polyConj (i j : Fin n) : MvPolynomial (Fin K) ℂ := X (ι (i, j, false)) - C Complex.I * X (ι (i, j, true))

variable {ι} in
/-- When the variables hold the coordinates of `u`, the entry polynomial evaluates to the entry of
    `u`. -/
theorem evalR_polyEntry_of {u : Matrix (Fin n) (Fin n) ℂ} {x : Fin K → ℝ} (hx : ∀ c, x (ι c) = coordVal u c)
    (i j : Fin n) : evalR x (polyEntry ι i j) = u i j := by
  simp only [polyEntry, evalR, map_add, map_mul, eval_X, eval_C, hx, coordVal]
  rw [mul_comm]
  exact Complex.re_add_im (u i j)

variable {ι} in
/-- When the variables hold the coordinates of `u`, the conjugate entry polynomial evaluates to the
    conjugate entry of `u`. -/
theorem evalR_polyConj_of {u : Matrix (Fin n) (Fin n) ℂ} {x : Fin K → ℝ} (hx : ∀ c, x (ι c) = coordVal u c)
    (i j : Fin n) : evalR x (polyConj ι i j) = star (u i j) := by
  simp only [polyConj, evalR, map_sub, map_mul, eval_X, eval_C, hx, coordVal]
  apply Complex.ext <;> simp

/-- **The action on a word as a matrix of polynomials.** -/
def polyAct : (W : Word Bool) → Matrix (Word.Index (fun _ => n) W) (Word.Index (fun _ => n) W)
    (MvPolynomial (Fin K) ℂ)
  | .empty => 1
  | .letter b => if b then Matrix.of (polyEntry ι) else Matrix.of (polyConj ι)
  | .tensor V W => polyAct V ⊗ₖ polyAct W

variable {ι} in
/-- When the variables hold the coordinates of `u`, the polynomial action matrix evaluates to the
    action of `u` on the word. -/
theorem map_polyAct_of {u : Matrix (Fin n) (Fin n) ℂ} {x : Fin K → ℝ} (hx : ∀ c, x (ι c) = coordVal u c) :
    ∀ W : Word Bool, (polyAct ι W).map (evalR x) = actR u W
  | .empty => by
    ext a b
    simp [polyAct, actR]
  | .letter b => by
    cases b
    · ext i j; simp [polyAct, actR, evalR_polyConj_of hx]
    · ext i j; simp [polyAct, actR, evalR_polyEntry_of hx]
  | .tensor V W => by
    ext a b
    simp only [polyAct, actR, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
    rw [← map_polyAct_of hx V, ← map_polyAct_of hx W]
    rfl

/-- Every entry of the polynomial action matrix of `W` has total degree at most the length of `W`. -/
theorem totalDegree_polyAct_le : ∀ (W : Word Bool) (a b : Word.Index (fun _ => n) W),
    (polyAct ι W a b).totalDegree ≤ wlen W
  | .empty, a, b => by
    simp only [polyAct, Matrix.one_apply, wlen]
    split_ifs <;> simp
  | .letter c, i, j => by
    have h1 : (X (ι (i, j, false)) : MvPolynomial (Fin K) ℂ).totalDegree ≤ 1 := by
      rw [totalDegree_X]
    have h2 : (C Complex.I * X (ι (i, j, true)) : MvPolynomial (Fin K) ℂ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    cases c
    · simp only [polyAct, Bool.false_eq_true, ite_false, Matrix.of_apply, polyConj, wlen]
      exact (totalDegree_sub _ _).trans (max_le h1 h2)
    · simp only [polyAct, ite_true, Matrix.of_apply, polyEntry, wlen]
      exact (totalDegree_add _ _).trans (max_le h1 h2)
  | .tensor V W, a, b => by
    simp only [polyAct, Matrix.kroneckerMap_apply, wlen]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_polyAct_le V a.1 b.1)
      (totalDegree_polyAct_le W a.2 b.2))

/-- **The polynomial of a coordinate of `actR u W * v - v`.** -/
def fixPoly (W : Word Bool) (v : Matrix (Word.Index (fun _ => n) W) Unit ℂ) (a : Word.Index (fun _ => n) W) :
    MvPolynomial (Fin K) ℂ :=
  (∑ k, polyAct ι W a k * C (v k ())) - C (v a ())

variable {ι} in
/-- When the real variables `x` hold the real coordinates of the matrix `u`, the real polynomial
    `fixPoly` evaluates to the corresponding coordinate of the action of `u` on the word vector
    `v`. -/
theorem evalR_fixPoly_of {u : Matrix (Fin n) (Fin n) ℂ} {x : Fin K → ℝ} (hx : ∀ c, x (ι c) = coordVal u c)
    (W : Word Bool) (v : Matrix (Word.Index (fun _ => n) W) Unit ℂ) (a : Word.Index (fun _ => n) W) :
    evalR x (fixPoly ι W v a) = (actR u W * v - v) a () := by
  simp only [fixPoly, map_sub, map_sum, map_mul, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  swap
  · simp [evalR]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_polyAct_of hx W]
  simp [evalR]

/-- The polynomial `fixPoly ι W v a` has total degree at most the length of the word `W`. -/
theorem totalDegree_fixPoly_le (W : Word Bool) (v : Matrix (Word.Index (fun _ => n) W) Unit ℂ)
    (a : Word.Index (fun _ => n) W) : (fixPoly ι W v a).totalDegree ≤ wlen W := by
  unfold fixPoly
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; exact totalDegree_polyAct_le ι W a k)

end SymPlGH.Decision.Bounded
