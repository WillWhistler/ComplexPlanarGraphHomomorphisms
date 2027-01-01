module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordCoords
public import SymPlGH.Algebra.Super.Basic

/-!
# Graded products of basis elements on a word

Theorem 15.22.

For a homogeneous `x` of degree `d` the graded embedding `embedAt w p x` is `embedH w p d x`
(`embedAt_homog`); on a word `t :: w` it is `x ⊗ 1` at the first position and
`Γ_t^d ⊗ embedAt w p x` at the later ones. Hence the graded product of basis elements over
`t :: w` is `(u_{g₀} Γ_t^{δ}) ⊗ (graded product over w)` with `δ` the total degree of the later
factors (`wordProd_cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList)
open Structure

variable {S : SiteAlphabet}

/-- The grading of a site raised to the power `e`. -/
def gradPow (t : Fin S.types) (e : ZMod 2) : Matrix (Fin (S.spin t)) (Fin (S.spin t)) ℂ :=
  diagonal fun a => Algebra.Super.sgn (e * S.parity t a.val)

/-- The parity powers multiply by adding exponents. -/
theorem gradPow_mul (t : Fin S.types) (e e' : ZMod 2) :
    gradPow t e * gradPow t e' = gradPow t (e + e') := by
  rw [gradPow, gradPow, gradPow, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← Algebra.Super.sgn_add, add_mul]

/-- The zeroth parity power is the identity. -/
theorem gradPow_zero (t : Fin S.types) : gradPow t 0 = 1 := by
  rw [gradPow, ← diagonal_one]
  congr 1
  funext a
  rw [zero_mul, Algebra.Super.sgn_zero]

/-- The natural-number reindexing of a matrix has the same entries. -/
theorem natMat_apply {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    natMat x a.val b.val = x a b := by
  simp [natMat, a.isLt, b.isLt]

/-- The graded embedding at the first site of `t :: w` is `x ⊗ₖ 1`. -/
theorem embedH_cons_zero (t : Fin S.types) (w : List (Fin S.types)) (e : ZMod 2)
    (x : SiteMat S t) :
    embedH (t :: w) 0 e (natMat x) = x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply, Matrix.one_apply]
  simp only [embedH, natMat_apply]

/-- The graded embedding at a later site of `t :: w` adds a parity factor on the first site. -/
theorem embedH_cons_succ (t : Fin S.types) (w : List (Fin S.types)) (p : ℕ) (e : ZMod 2)
    (y : ℕ → ℕ → ℂ) :
    embedH (t :: w) (p + 1) e y = gradPow t e ⊗ₖ embedH w p e y := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply, gradPow, diagonal_apply]
  simp only [embedH]

/-- The graded embedding of zero is zero. -/
theorem embedH_zero : ∀ (w : List (Fin S.types)) (p : ℕ), p < w.length → ∀ e : ZMod 2,
    embedH w p e (fun _ _ => (0 : ℂ)) = 0
  | [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | t :: w, 0, _, e => by ext a b; simp [embedH]
  | t :: w, p + 1, h, e => by
    rw [embedH_cons_succ, embedH_zero w p (by simp at h; omega) e, kronecker_zero]

/-- The natural matrix of zero is zero. -/
theorem natMat_zero {n : ℕ} : natMat (0 : Matrix (Fin n) (Fin n) ℂ) = fun _ _ => 0 := by
  funext i j; simp [natMat]

/-- **The graded embedding of a homogeneous operator.** -/
theorem embedAt_homog (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p])
    (d : ZMod 2) (hx : Algebra.Super.IsHom (sitePar S w[p]) d x) :
    embedAt w p x = embedH w p d (natMat x) := by
  unfold embedAt
  rw [hx.evenPart_eq, hx.oddPart_eq]
  rcases Algebra.Super.zmod2_cases d with rfl | rfl
  · simp only [ite_true, natMat_zero]
    rw [embedH_zero w p p.isLt, add_zero]
  · have : (1 : ZMod 2) ≠ 0 := by decide
    simp only [this, ite_false, natMat_zero]
    rw [embedH_zero w p p.isLt, zero_add]

/-- The ordered product of Kronecker products is the Kronecker product of the ordered products. -/
theorem list_prod_kron {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] :
    ∀ (n : ℕ) (A : Fin n → Matrix m m ℂ) (B : Fin n → Matrix k k ℂ),
      (List.ofFn fun p => A p ⊗ₖ B p).prod = (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod
  | 0, A, B => by simp
  | n + 1, A, B => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_kron n, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ (f := B), List.prod_cons, mul_kronecker_mul]

/-- The ordered product of grading powers is the grading power of the sum of the exponents. -/
theorem list_prod_gradPow (t : Fin S.types) :
    ∀ (n : ℕ) (e : Fin n → ZMod 2), (List.ofFn fun p => gradPow t (e p)).prod =
      gradPow t (∑ p, e p)
  | 0, e => by simp [gradPow_zero]
  | n + 1, e => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_gradPow t n, gradPow_mul, Fin.sum_univ_succ]

variable {G : ∀ t, GroupBasis S t}

/-- Tuples of basis indices over a word. -/
abbrev WordIdx (G : ∀ t, GroupBasis S t) (w : List (Fin S.types)) :=
  (p : Fin w.length) → (G w[p]).D

/-- The graded product of basis elements over a word. -/
def wordProd (w : List (Fin S.types)) (g : WordIdx G w) :
    Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  (List.ofFn fun p => embedAt w p ((G w[p]).u (g p))).prod

/-- Each site basis unitary is homogeneous of its degree. -/
theorem isHom_basis (t : Fin S.types) (g : (G t).D) :
    Algebra.Super.IsHom (sitePar S t) ((G t).deg g) ((G t).u g) :=
  fun a b h => (G t).basis.homogeneous g a b h

/-- **The graded product over `t :: w`.** -/
theorem wordProd_cons (t : Fin S.types) (w : List (Fin S.types)) (g : WordIdx G (t :: w)) :
    wordProd (t :: w) g =
      ((G t).u (g 0) * gradPow t (∑ p : Fin w.length, (G w[p]).deg (g p.succ))) ⊗ₖ
        wordProd w (fun p => g p.succ) := by
  unfold wordProd
  rw [List.ofFn_succ, List.prod_cons]
  have h0 : embedAt (t :: w) 0 ((G t).u (g 0)) =
      (G t).u (g 0) ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := by
    rw [embedAt_homog (t :: w) 0 _ _ (isHom_basis t (g 0))]
    exact embedH_cons_zero t w _ _
  have hs : ∀ p : Fin w.length, embedAt (t :: w) p.succ ((G w[p]).u (g p.succ)) =
      gradPow t ((G w[p]).deg (g p.succ)) ⊗ₖ embedAt w p ((G w[p]).u (g p.succ)) := by
    intro p
    rw [embedAt_homog (t :: w) p.succ _ _ (isHom_basis w[p] (g p.succ)),
      embedAt_homog w p _ _ (isHom_basis w[p] (g p.succ))]
    exact embedH_cons_succ t w p _ _
  change embedAt (t :: w) 0 ((G t).u (g 0)) *
      (List.ofFn fun p : Fin w.length => embedAt (t :: w) p.succ ((G w[p]).u (g p.succ))).prod = _
  rw [h0, funext hs, list_prod_kron, list_prod_gradPow, ← mul_kronecker_mul, Matrix.one_mul]

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
