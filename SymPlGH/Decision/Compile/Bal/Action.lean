module

public import SymPlGH.Decision.Compile.Bal.Compile
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The checks of the reference and of its actions

Section 43: both regular actions are required to be star representations for the same star, checking
$a^\#=L_a^*1=R_a^*1$, $L_{a^\#}=L_a^*$, $R_{a^\#}=R_a^*$ on a basis, and on every supplied bimodule the two
units, `L_aL_b=L_{ab}`, `R_aR_b=R_{ba}`, `L_aR_b=R_bL_a` and both star identities are checked on the basis. A
shape lists, for the basis `b_i` of the reference, the matrices of its left and right actions on the reference
(code `0`) and on every letter. The action checks
(`Shape.ActionChecks`) say, with `L_i` the left regular matrices and `τ` the matrix trace: the `L_i`
are self-adjoint, orthonormal for `τ`, with `Σ L_i² = 1`, closed under products with structure
constants `τ(L_l L_i L_j)`, and they are the left regular representation in their own basis
(`(L_i)_{mn} = τ(L_m L_i L_n)`), the right regular matrices being `(R_i)_{mn} = τ(L_m L_n L_i)`; on
every letter the left and the right actions are self-adjoint, multiply by the same structure
constants (the right one reversed), are unital and commute. They are one list of formulas
(`Shape.actF`, `Shape.actF_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile
open scoped Matrix

/-- The square matrix of a flat matrix on its first `n` coordinates. -/
def fmat (n : ℕ) (F : FM) : Matrix (Fin n) (Fin n) ℂ := fun i j => F i j

/-- The flat product of two flat matrices reads as the product of the matrices. -/
theorem fmat_fmul (n : ℕ) (F G : FM) : fmat n (fmul n n n F G) = fmat n F * fmat n G := by
  ext i j
  simp only [fmat, fmul, Matrix.mul_apply, i.isLt, j.isLt, and_self, ite_true]
  exact (Fin.sum_univ_eq_sum_range (fun m => F i m * G m j) n).symm

/-- The flat adjoint reads as the conjugate transpose. -/
theorem fmat_fadj (n : ℕ) (F : FM) : fmat n (fadj n n F) = (fmat n F)ᴴ := by
  ext i j
  simp [fmat, fadj, Matrix.conjTranspose_apply, i.isLt, j.isLt]

/-- The flat identity reads as the identity matrix. -/
theorem fmat_fid (n : ℕ) : fmat n (fid n) = 1 := by
  ext i j
  simp only [fmat, fid, Matrix.one_apply, i.isLt, and_true, Fin.val_inj]

/-- Boxing a flat matrix to `n × n` does not change its reading at size `n`. -/
theorem fmat_fbox (n : ℕ) (F : FM) : fmat n (fbox n n F) = fmat n F := by
  ext i j
  simp [fmat, fbox, i.isLt, j.isLt]

/-- Reading a flat matrix at size `n` is additive. -/
theorem fmat_add (n : ℕ) (F G : FM) : fmat n (F + G) = fmat n F + fmat n G := rfl

/-- Reading a flat matrix commutes with scalar multiplication. -/
theorem fmat_smul (n : ℕ) (a : ℂ) (F : FM) : fmat n (a • F) = a • fmat n F := rfl

/-- Reading a flat matrix commutes with finite sums. -/
theorem fmat_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → FM) :
    fmat n (∑ t ∈ s, f t) = ∑ t ∈ s, fmat n (f t) := by
  ext i j
  simp [fmat, Finset.sum_apply, Matrix.sum_apply]

/-- Two flat matrices have equal boxes at size `n` exactly when they read as the same `n × n`
    matrix. -/
theorem fbox_eq_iff (n : ℕ) (F G : FM) : fbox n n F = fbox n n G ↔ fmat n F = fmat n G := by
  constructor
  · intro h
    rw [← fmat_fbox, h, fmat_fbox]
  · intro h
    funext i j
    unfold fbox
    by_cases hij : i < n ∧ j < n
    · rw [ite_of hij, ite_of hij]
      exact congrFun (congrFun h ⟨i, hij.1⟩) ⟨j, hij.2⟩
    · rw [ite_of_not hij, ite_of_not hij]

/-- The symbolic trace of the first `n` coordinates. -/
def strS (n : ℕ) (S : SM) : CP := sumCP ((List.range n).map fun m => getE S m m)

/-- The symbolic trace `strS n S` evaluates to the trace of the value of `S`. -/
theorem eval_strS (y : ℕ → ℝ) (n : ℕ) (S : SM) : (strS n S).eval y = Matrix.trace (fmat n (SM.eval y S)) := by
  rw [strS, eval_sumCP, List.map_map, Matrix.trace]
  simp only [Matrix.diag, fmat, SM.eval]
  rw [Fin.sum_univ_eq_sum_range (fun m => (getE S m m).eval y) n, ← list_sum_range_map]
  rfl

/-- The value of a symbolic sum of matrices reads as the sum of the values. -/
theorem eval_sumS_fmat (y : ℕ → ℝ) (n : ℕ) (l : List SM) :
    fmat n (SM.eval y (sumS n n l)) = (l.map fun S => fmat n (SM.eval y S)).sum := by
  rw [eval_sumS, fmat_fbox]
  induction l with
  | nil => rfl
  | cons S l ih => simp only [List.map_cons, List.sum_cons, fmat_add, ih]

/-- The sum of `f` over `List.range n` is the sum over `Fin n`. -/
theorem sum_range_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

namespace Shape

variable (s : Shape)

/-- The left regular matrices `L_i` of the basis of the reference. -/
def regL (A : ℕ → FM) (i : Fin s.kdim) : Matrix (Fin s.kdim) (Fin s.kdim) ℂ := fmat s.kdim (s.mat A (s.actLIdx 0 i))
/-- The right regular matrices `R_i`. -/
def regR (A : ℕ → FM) (i : Fin s.kdim) : Matrix (Fin s.kdim) (Fin s.kdim) ℂ := fmat s.kdim (s.mat A (s.actRIdx 0 i))
/-- The left action matrices of the basis on the letter `g`. -/
def letL (A : ℕ → FM) (g : ℕ) (i : Fin s.kdim) : Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
  fmat (s.dim g) (s.mat A (s.actLIdx (g + 1) i))
/-- The right action matrices of the basis on the letter `g`. -/
def letR (A : ℕ → FM) (g : ℕ) (i : Fin s.kdim) : Matrix (Fin (s.dim g)) (Fin (s.dim g)) ℂ :=
  fmat (s.dim g) (s.mat A (s.actRIdx (g + 1) i))

/-- The structure constants `τ(L_l L_i L_j)`. -/
def cst (A : ℕ → FM) (l i j : Fin s.kdim) : ℂ := Matrix.trace (s.regL A l * s.regL A i * s.regL A j)

/-- The checks of one letter: self-adjoint left and right actions with the structure constants of
the reference (the right one reversed), unital, commuting. -/
structure LetterChecks (A : ℕ → FM) (g : ℕ) : Prop where
  mulL : ∀ i j, s.letL A g i * s.letL A g j = ∑ l, s.cst A l i j • s.letL A g l
  unitL : ∑ i, Matrix.trace (s.regL A i) • s.letL A g i = 1
  saL : ∀ i, (s.letL A g i)ᴴ = s.letL A g i
  mulR : ∀ i j, s.letR A g i * s.letR A g j = ∑ l, s.cst A l j i • s.letR A g l
  unitR : ∑ i, Matrix.trace (s.regL A i) • s.letR A g i = 1
  saR : ∀ i, (s.letR A g i)ᴴ = s.letR A g i
  comm : ∀ i j, s.letL A g i * s.letR A g j = s.letR A g j * s.letL A g i

/-- **The action checks** of Section 43. -/
structure ActionChecks (A : ℕ → FM) : Prop where
  sa : ∀ i, (s.regL A i)ᴴ = s.regL A i
  orth : ∀ i j, Matrix.trace (s.regL A i * s.regL A j) = if i = j then 1 else 0
  sumSq : ∑ i, s.regL A i * s.regL A i = 1
  mul : ∀ i j, s.regL A i * s.regL A j = ∑ l, s.cst A l i j • s.regL A l
  regLeft : ∀ i m n, s.regL A i m n = s.cst A m i n
  regRight : ∀ i m n, s.regR A i m n = s.cst A m n i
  letters : ∀ g < s.dims.length, s.LetterChecks A g

variable (Ms : ℕ → SM)

/-- The symbolic structure constant `τ(L_l L_i L_j)`. -/
def scst (l i j : ℕ) : CP :=
  strS s.kdim (mulS s.kdim s.kdim s.kdim (mulS s.kdim s.kdim s.kdim (s.sL1 Ms 0 l) (s.sL1 Ms 0 i)) (s.sL1 Ms 0 j))

/-- A scalar as a `1 × 1` symbolic matrix. -/
def sc (a : CP) : SM := tab 1 1 fun _ _ => a

/-- The formulas of the checks of the letter `g`. -/
def letF (g : ℕ) : List RFormula :=
  let k := s.kdim
  let d := s.cdim (g + 1)
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    eqF d d (mulS d d d (s.sL1 Ms (g + 1) i) (s.sL1 Ms (g + 1) j))
      (sumS d d ((List.range k).map fun l => scaleS d d (s.scst Ms l i j) (s.sL1 Ms (g + 1) l)))) ++
  [eqF d d (sumS d d ((List.range k).map fun i => scaleS d d (strS k (s.sL1 Ms 0 i)) (s.sL1 Ms (g + 1) i)))
    (idS d)] ++
  ((List.range k).map fun i => eqF d d (adjS d d (s.sL1 Ms (g + 1) i)) (s.sL1 Ms (g + 1) i)) ++
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    eqF d d (mulS d d d (s.sR1 Ms (g + 1) i) (s.sR1 Ms (g + 1) j))
      (sumS d d ((List.range k).map fun l => scaleS d d (s.scst Ms l j i) (s.sR1 Ms (g + 1) l)))) ++
  [eqF d d (sumS d d ((List.range k).map fun i => scaleS d d (strS k (s.sL1 Ms 0 i)) (s.sR1 Ms (g + 1) i)))
    (idS d)] ++
  ((List.range k).map fun i => eqF d d (adjS d d (s.sR1 Ms (g + 1) i)) (s.sR1 Ms (g + 1) i)) ++
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    eqF d d (mulS d d d (s.sL1 Ms (g + 1) i) (s.sR1 Ms (g + 1) j))
      (mulS d d d (s.sR1 Ms (g + 1) j) (s.sL1 Ms (g + 1) i)))

/-- **The formulas of the action checks.** -/
def actF : List RFormula :=
  let k := s.kdim
  ((List.range k).map fun i => eqF k k (adjS k k (s.sL1 Ms 0 i)) (s.sL1 Ms 0 i)) ++
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    eqF 1 1 (sc (strS k (mulS k k k (s.sL1 Ms 0 i) (s.sL1 Ms 0 j))))
      (sc (if i = j then CP.int 1 else CP.int 0))) ++
  [eqF k k (sumS k k ((List.range k).map fun i => mulS k k k (s.sL1 Ms 0 i) (s.sL1 Ms 0 i))) (idS k)] ++
  ((List.range k).flatMap fun i => (List.range k).map fun j =>
    eqF k k (mulS k k k (s.sL1 Ms 0 i) (s.sL1 Ms 0 j))
      (sumS k k ((List.range k).map fun l => scaleS k k (s.scst Ms l i j) (s.sL1 Ms 0 l)))) ++
  ((List.range k).map fun i => eqF k k (s.sL1 Ms 0 i) (tab k k fun m n => s.scst Ms m i n)) ++
  ((List.range k).map fun i => eqF k k (s.sR1 Ms 0 i) (tab k k fun m n => s.scst Ms m n i)) ++
  (List.range s.dims.length).flatMap fun g => s.letF Ms g

end Shape

end SymPlGH.Decision.Compile.Bal
