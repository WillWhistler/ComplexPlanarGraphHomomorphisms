module

public import SymPlGH.Algebra.Super.Statements
public import Mathlib.Analysis.Complex.Order

/-!
# Homogeneous matrices for a diagonal grading

For the grading operator `Γ = diag((-1)^{par})` of `ℂ^n`:

* `Γ x Γ` has entries `(-1)^{par a + par b} x_{ab}` (`gradingOp_conj_apply`); the even and odd
  parts keep the entries with `par a + par b = 0`, resp. `= 1` (`evenPart_apply`, `oddPart_apply`);
* `IsHom par p x`: `x` is homogeneous of parity `p`; then `Γ x Γ = (-1)^p x` and its parts are `x`
  and `0` in the right order; products, adjoints and sums of homogeneous matrices are homogeneous;
* `trace_eq_zero_of_odd`: an odd matrix has trace zero;
* for homogeneous `z`, `y`: `Supercommutes par z y ↔ z y = (-1)^{|z||y|} y z`
  (`supercommutes_hom_iff`);
* a graded subalgebra contains the parts of its elements (`evenPart_mem`, `oddPart_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- The grading operator squares to the identity. -/
theorem gradingOp_mul_self : gradingOp par * gradingOp par = 1 := by
  rw [gradingOp, diagonal_mul_diagonal]
  ext i j; simp [diagonal, Matrix.one_apply, sgn_mul_self]

/-- Conjugating a matrix by the grading operator multiplies its `(a, b)` entry by `(-1)^{par a +
    par b}`. -/
theorem gradingOp_conj_apply (x : Matrix n n ℂ) (a b : n) :
    (gradingOp par * x * gradingOp par) a b = sgn (par a + par b) * x a b := by
  rw [gradingOp, mul_diagonal, diagonal_mul, sgn_add]; ring

/-- The even part of a matrix keeps the entries `(a, b)` with `par a + par b = 0` and sets the
    others to zero. -/
theorem evenPart_apply (x : Matrix n n ℂ) (a b : n) :
    evenPart par x a b = if par a + par b = 0 then x a b else 0 := by
  rw [evenPart, Matrix.smul_apply, Matrix.add_apply, gradingOp_conj_apply]
  rcases zmod2_cases (par a + par b) with h | h
  · rw [h]; simp [sgn_zero]; ring
  · rw [h]; simp [sgn_one]

/-- The odd part of a matrix keeps the entries `(a, b)` with `par a + par b = 1` and sets the
    others to zero. -/
theorem oddPart_apply (x : Matrix n n ℂ) (a b : n) :
    oddPart par x a b = if par a + par b = 0 then 0 else x a b := by
  rw [oddPart, Matrix.smul_apply, Matrix.sub_apply, gradingOp_conj_apply]
  rcases zmod2_cases (par a + par b) with h | h
  · rw [h]; simp [sgn_zero]
  · rw [h]; simp [sgn_one]; ring

/-- Every matrix is the sum of its even and odd parts. -/
theorem evenPart_add_oddPart (x : Matrix n n ℂ) : evenPart par x + oddPart par x = x := by
  ext a b; rw [Matrix.add_apply, evenPart_apply, oddPart_apply]; split_ifs <;> simp

/-- `x` is homogeneous of parity `p`. -/
def IsHom (par : n → ZMod 2) (p : ZMod 2) (x : Matrix n n ℂ) : Prop :=
  ∀ a b, x a b ≠ 0 → par a + par b = p

/-- The even part of a matrix is homogeneous of degree zero. -/
theorem isHom_evenPart (x : Matrix n n ℂ) : IsHom par 0 (evenPart par x) := by
  intro a b h; rw [evenPart_apply] at h; by_contra h'; exact h (ite_eq_right h')

/-- The odd part of a matrix is homogeneous of degree one. -/
theorem isHom_oddPart (x : Matrix n n ℂ) : IsHom par 1 (oddPart par x) := by
  intro a b h; rw [oddPart_apply] at h
  rcases zmod2_cases (par a + par b) with e | e
  · exact absurd (ite_eq_left e) h
  · exact e

/-- Conjugation by the grading operator multiplies a homogeneous matrix of degree `p` by the sign
    `(-1)^p`. -/
theorem IsHom.conj {p : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par p x) :
    gradingOp par * x * gradingOp par = sgn p • x := by
  ext a b; rw [gradingOp_conj_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x a b = 0
  · simp [h]
  · rw [hx a b h]

/-- The even part of a homogeneous matrix is the matrix itself if it is even and zero if it is odd. -/
theorem IsHom.evenPart_eq {p : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par p x) :
    evenPart par x = if p = 0 then x else 0 := by
  ext a b; rw [evenPart_apply]
  by_cases h : x a b = 0
  · split_ifs <;> simp [h]
  · rw [hx a b h]; split_ifs <;> simp_all

/-- The odd part of a homogeneous matrix is zero if it is even and the matrix itself if it is odd. -/
theorem IsHom.oddPart_eq {p : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par p x) :
    oddPart par x = if p = 0 then 0 else x := by
  ext a b; rw [oddPart_apply]
  by_cases h : x a b = 0
  · split_ifs <;> simp [h]
  · rw [hx a b h]; split_ifs <;> simp_all

/-- The product of homogeneous matrices of degrees `p` and `q` is homogeneous of degree `p + q`. -/
theorem IsHom.mul {p q : ZMod 2} {x y : Matrix n n ℂ} (hx : IsHom par p x) (hy : IsHom par q y) :
    IsHom par (p + q) (x * y) := by
  intro a b h
  rw [Matrix.mul_apply] at h
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hx a c (left_ne_zero_of_mul hc)
  have h2 := hy c b (right_ne_zero_of_mul hc)
  have : par c + par c = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  linear_combination h1 + h2 - this

/-- The conjugate transpose of a homogeneous matrix is homogeneous of the same degree. -/
theorem IsHom.conjTranspose {p : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par p x) :
    IsHom par p xᴴ := by
  intro a b h
  rw [conjTranspose_apply] at h
  rw [add_comm]; exact hx b a (fun e => h (by rw [e, star_zero]))

/-- A scalar multiple of a homogeneous matrix is homogeneous of the same degree. -/
theorem IsHom.smul {p : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par p x) (c : ℂ) :
    IsHom par p (c • x) := by
  intro a b h; rw [Matrix.smul_apply] at h; exact hx a b (right_ne_zero_of_mul h)

/-- The sum of two homogeneous matrices of the same degree is homogeneous of that degree. -/
theorem IsHom.add {p : ZMod 2} {x y : Matrix n n ℂ} (hx : IsHom par p x) (hy : IsHom par p y) :
    IsHom par p (x + y) := by
  intro a b h; rw [Matrix.add_apply] at h
  by_cases h1 : x a b = 0
  · rw [h1, zero_add] at h; exact hy a b h
  · exact hx a b h1

/-- The zero matrix is homogeneous of every degree. -/
theorem isHom_zero (p : ZMod 2) : IsHom par p (0 : Matrix n n ℂ) := fun _ _ h => absurd rfl h

/-- The identity matrix is even. -/
theorem isHom_one : IsHom par 0 (1 : Matrix n n ℂ) := by
  intro a b h
  rw [Matrix.one_apply] at h
  split_ifs at h with e
  · subst e; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · exact absurd rfl h

/-- A finite sum of homogeneous matrices of the same degree is homogeneous of that degree. -/
theorem IsHom.sum {ι : Type} (s : Finset ι) {p : ZMod 2} (f : ι → Matrix n n ℂ)
    (hf : ∀ i, IsHom par p (f i)) : IsHom par p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHom_zero p
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

/-- An odd matrix has trace zero. -/
theorem trace_eq_zero_of_odd {x : Matrix n n ℂ} (hx : IsHom par 1 x) : x.trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_contra h
  have := hx a a h
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at this
  exact absurd this (by decide)

/-- For homogeneous `z`, `y`: supercommutation is `z y = (-1)^{|z||y|} y z`. -/
theorem supercommutes_hom_iff {p q : ZMod 2} {z y : Matrix n n ℂ} (hz : IsHom par p z)
    (hy : IsHom par q y) : Supercommutes par z y ↔ z * y = sgn (p * q) • (y * z) := by
  unfold Supercommutes
  rw [hz.evenPart_eq, hz.oddPart_eq, hy.evenPart_eq, hy.oddPart_eq]
  rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl <;>
    simp [sgn_zero, sgn_one, show (1 : ZMod 2) ≠ 0 by decide]

/-- A graded star subalgebra contains the even part of each of its elements. -/
theorem evenPart_mem {A : GradedStarSub par} {x : Matrix n n ℂ} (hx : x ∈ A.carrier) :
    evenPart par x ∈ A.carrier :=
  A.carrier.smul_mem (A.carrier.add_mem hx (A.graded_mem x hx)) _

/-- A graded star subalgebra contains the odd part of each of its elements. -/
theorem oddPart_mem {A : GradedStarSub par} {x : Matrix n n ℂ} (hx : x ∈ A.carrier) :
    oddPart par x ∈ A.carrier :=
  A.carrier.smul_mem (A.carrier.sub_mem hx (A.graded_mem x hx)) _

/-- The grading operator is self-adjoint. -/
theorem gradingOp_herm : (gradingOp par)ᴴ = gradingOp par := by
  rw [gradingOp, diagonal_conjTranspose]
  congr 1; funext i; simp [sgn]
  all_goals (split_ifs <;> simp)

end SymPlGH.Algebra.Super
