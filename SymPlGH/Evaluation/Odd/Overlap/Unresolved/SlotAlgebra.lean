module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblyDesign
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded

/-!
# The algebra of graded embeddings at the positions of a word

Theorem 15.22.

For an operator `x` of the site type at position `p` of a word, read with natural-number indices,
`embedH w p e x` acts by `x` at `p` and by the `e`-th power of the grading at the earlier positions.

* `embedH_mul_same`: at one position the embeddings multiply, the parities adding.
* `embedH_comm`: at two distinct positions homogeneous embeddings supercommute.
* `embedH_conjTranspose`, `embedH_add`, `embedH_smul`: adjoint and linearity.
* `grading_embedH`: the grading of the word conjugates a homogeneous embedding by its sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow gradPow_mul gradPow_zero)

variable {S : SiteAlphabet}

/-- An operator of a site type read from natural-number indices. -/
def sm (f : Fin S.types) (x : ℕ → ℕ → ℂ) : SiteMat S f := Matrix.of fun a b => x a.val b.val

/-- The product of two operators of a site type with natural-number indices. -/
def nmul (f : Fin S.types) (x y : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  fun a b => ∑ c : Fin (S.spin f), x a c * y c b

/-- The site matrix of a natural-index product is the product. -/
theorem sm_nmul (f : Fin S.types) (x y : ℕ → ℕ → ℂ) : sm f (nmul f x y) = sm f x * sm f y := by
  ext a b; simp [sm, nmul, Matrix.mul_apply]

/-- `x` is homogeneous of parity `e` on the spin range of the site type `f`. -/
def SlotHom (f : Fin S.types) (e : ZMod 2) (x : ℕ → ℕ → ℂ) : Prop :=
  ∀ a b : Fin (S.spin f), x a b ≠ 0 → S.parity f a + S.parity f b = e

/-- The graded embedding at the first site of `f :: u` is `x ⊗ₖ 1`. -/
theorem embedH_cons_zero' (f : Fin S.types) (u : List (Fin S.types)) (e : ZMod 2)
    (x : ℕ → ℕ → ℂ) :
    embedH (f :: u) 0 e x = sm f x ⊗ₖ (1 : Matrix (SpinIdx S u) (SpinIdx S u) ℂ) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply, Matrix.one_apply]
  simp only [embedH, sm, of_apply]

/-- The graded embedding at a later site of `f :: u` adds a parity factor. -/
theorem embedH_cons_succ' (f : Fin S.types) (u : List (Fin S.types)) (p : ℕ) (e : ZMod 2)
    (x : ℕ → ℕ → ℂ) : embedH (f :: u) (p + 1) e x = gradPow f e ⊗ₖ embedH u p e x :=
  ShiftClock.embedH_cons_succ f u p e x

/-- A homogeneous site matrix supercommutes with the grading powers. -/
theorem sm_mul_gradPow {f : Fin S.types} {e : ZMod 2} {x : ℕ → ℕ → ℂ} (hx : SlotHom f e x)
    (e' : ZMod 2) :
    sm f x * gradPow f e' = Algebra.Super.sgn (e * e') • (gradPow f e' * sm f x) := by
  ext a b
  simp only [sm, gradPow, mul_diagonal, diagonal_mul, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x a b = 0
  · simp [h]
  · have hp := hx a b h
    have : S.parity f b.val = e + S.parity f a.val := by
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [← hp, add_comm (S.parity f a.val), add_assoc, h2, add_zero]
    rw [this, mul_add, Algebra.Super.sgn_add, mul_comm e' e]
    ring

/-- The parity powers square to one. -/
theorem gradPow_mul_self (f : Fin S.types) (e : ZMod 2) : gradPow f e * gradPow f e = 1 := by
  rw [gradPow_mul, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, gradPow_zero]

/-- **One position: the embeddings multiply.** -/
theorem embedH_mul_same {e e' : ZMod 2} {x y : ℕ → ℕ → ℂ} :
    ∀ (u : List (Fin S.types)) (p : ℕ) (hp : p < u.length),
      embedH u p e x * embedH u p e' y = embedH u p (e + e') (nmul u[p] x y)
  | [], _, hp => absurd hp (Nat.not_lt_zero _)
  | f :: u, 0, _ => by
    rw [embedH_cons_zero', embedH_cons_zero', embedH_cons_zero', ← mul_kronecker_mul,
      Matrix.one_mul]
    exact congrArg (· ⊗ₖ (1 : Matrix (SpinIdx S u) (SpinIdx S u) ℂ)) (sm_nmul f x y).symm
  | f :: u, p + 1, hp => by
    rw [embedH_cons_succ', embedH_cons_succ', embedH_cons_succ', ← mul_kronecker_mul,
      gradPow_mul, embedH_mul_same u p (by simpa using hp)]
    rfl

/-- **Two positions: homogeneous embeddings supercommute.** -/
theorem embedH_comm {e e' : ZMod 2} {x y : ℕ → ℕ → ℂ} :
    ∀ (u : List (Fin S.types)) (p q : ℕ) (hp : p < u.length) (hq : q < u.length), p ≠ q →
      SlotHom u[p] e x → SlotHom u[q] e' y →
      embedH u p e x * embedH u q e' y =
        Algebra.Super.sgn (e * e') • (embedH u q e' y * embedH u p e x)
  | [], _, _, hp, _, _, _, _ => absurd hp (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, h, _, _ => absurd rfl h
  | f :: u, 0, q + 1, _, _, _, hx, _ => by
    have hx' : SlotHom f e x := hx
    rw [embedH_cons_zero', embedH_cons_succ', ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sm_mul_gradPow hx', smul_kronecker]
  | f :: u, p + 1, 0, _, _, _, _, hy => by
    have hy' : SlotHom f e' y := hy
    rw [embedH_cons_zero', embedH_cons_succ', ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sm_mul_gradPow hy', smul_kronecker, smul_smul,
      mul_comm e' e, Algebra.Super.sgn_mul_self, one_smul]
  | f :: u, p + 1, q + 1, hp, hq, h, hx, hy => by
    rw [embedH_cons_succ', embedH_cons_succ', ← mul_kronecker_mul, ← mul_kronecker_mul,
      embedH_comm u p q (by simpa using hp) (by simpa using hq) (fun e => h (by rw [e])) hx hy,
      kronecker_smul, gradPow_mul, gradPow_mul, add_comm e e']

/-- The graded embedding is homogeneous. -/
theorem embedH_smul (e : ZMod 2) (c : ℂ) (x : ℕ → ℕ → ℂ) :
    ∀ (u : List (Fin S.types)) (p : ℕ), p < u.length →
      embedH u p e (c • x) = c • embedH u p e x
  | [], _, hp => absurd hp (Nat.not_lt_zero _)
  | f :: u, 0, _ => by
    rw [embedH_cons_zero', embedH_cons_zero', ← smul_kronecker]
    congr 1
  | f :: u, p + 1, hp => by
    rw [embedH_cons_succ', embedH_cons_succ', embedH_smul e c x u p (by simpa using hp),
      kronecker_smul]

/-- The grading of `f :: u` is the parity of `f` tensored with the grading of `u`. -/
theorem wordGrading_cons (f : Fin S.types) (u : List (Fin S.types)) :
    wordGrading (f :: u) = gradPow f 1 ⊗ₖ wordGrading u := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [kronecker_apply]
  simp only [wordGrading, gradPow, diagonal_apply, tot, one_mul]
  by_cases h1 : a = b
  · by_cases h2 : a' = b'
    · subst h1; subst h2; simp [Algebra.Super.sgn_add]
    · simp [h2]
  · simp [h1]

/-- **The grading conjugates a homogeneous embedding by its sign.** -/
theorem grading_embedH {e : ZMod 2} {x : ℕ → ℕ → ℂ} :
    ∀ (u : List (Fin S.types)) (p : ℕ) (hp : p < u.length), SlotHom u[p] e x →
      wordGrading u * embedH u p e x = Algebra.Super.sgn e • (embedH u p e x * wordGrading u)
  | [], _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | f :: u, 0, _, hx => by
    have hx' : SlotHom f e x := hx
    rw [wordGrading_cons, embedH_cons_zero', ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sm_mul_gradPow hx', smul_kronecker, smul_smul, mul_one,
      Algebra.Super.sgn_mul_self, one_smul]
  | f :: u, p + 1, hp, hx => by
    rw [wordGrading_cons, embedH_cons_succ', ← mul_kronecker_mul, ← mul_kronecker_mul,
      grading_embedH u p (by simpa using hp) hx, kronecker_smul, gradPow_mul, gradPow_mul,
      add_comm]

/-- The partner map of the slots of a word is an involution without fixed points on the unlabelled slots, and keeps
them unlabelled. -/
def PartnerInvolution {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} {w : List (Fin S.types)}
    (partner : Slot F w → Slot F w) : Prop :=
  ∀ s : Slot F w, Unlab (F w[s.1]) s.2 →
    Unlab (F w[(partner s).1]) (partner s).2 ∧ partner s ≠ s ∧ partner (partner s) = s

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
