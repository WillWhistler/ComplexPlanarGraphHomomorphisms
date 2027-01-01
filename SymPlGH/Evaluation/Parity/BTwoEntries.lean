module

public import SymPlGH.Evaluation.Parity.TriangleCommute
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceHost

/-!
# Entries of `Q` and `Q*` as bowtie sums

Section 16: the Choi tensor of `Q` is two mixed
triangles joined at their centre. With `U_c(i,j) = n^{-1/2} S̄(c,i) S̄(i,j)
S(c,j)`:

* `n² (Q X)(p',r') = ∑_{p,r,c} X(p,r) S̄(c,p') S̄(p',p) S(c,p) S(c,r') S(r',r) S̄(c,r)`;
* `n² (Q* X)(p',r') = ∑_{p,r,c} X(p,r) S(c,p) S(p,p') S̄(c,p') S̄(c,r) S̄(r,r') S(c,r')`.

Also the triangle data of an ordinary lift whose core has diagonal one.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.Assembly SymPlGH.Evaluation.Parity.Channel SymPlGH.ProjectingSpider
open scoped BigOperators Matrix ComplexConjugate

/-- The triangle data of an ordinary lift with core diagonal one (Lemma 16.2: `S` symmetric Hadamard
with unimodular entries, `S(i,i) = 1`). -/
def triangleDataOfLift {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)
    (hdiag : ∀ a, L.core a a = 1) : TriangleData L.order where
  H := L.core
  scale := (Real.sqrt L.order : ℂ)
  order_pos := L.order_pos
  scale_sq := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  scale_real := Complex.conj_ofReal _
  symmetric a b := by
    have := congrFun (congrFun L.core_symmetric a) b
    simpa [Matrix.transpose_apply] using this.symm
  diagonal_one := hdiag
  row_hadamard := L.hadamard
  entry_unit a b := by
    obtain ⟨k, hk, hpow⟩ := L.core_torsion a b
    rw [mul_comm]
    exact star_mul_self_of_torsion hk hpow

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The squared modulus of the inverse scale is `1 / n`. -/
alias scale_mul_star := SymPlGH.Evaluation.Ordinary.scale_inv_mul_star

/-- The bowtie of `Q`. -/
def qTie (c p p' r r' : Fin n) : ℂ :=
  star (D.H c p') * star (D.H p' p) * D.H c p * (D.H c r' * D.H r' r * star (D.H c r))

/-- The bowtie of `Q*`. -/
def qsTie (c p p' r r' : Fin n) : ℂ :=
  D.H c p * D.H p p' * star (D.H c p') * (star (D.H c r) * star (D.H r r') * D.H c r')

/-- The entries of `n² Q X` as bowtie sums. -/
theorem Q_entry (X : Mat) (p' r' : Fin n) :
    (n : ℂ) ^ 2 * D.Q X p' r' = ∑ p, ∑ r, ∑ c, X p r * D.qTie c p p' r r' := by
  simp only [Q, avg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, U, triangleSlice, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hs := D.scale_mul_star
  have hn := D.n_ne_zero
  simp only [qTie, star_mul, star_star]
  have e : (n : ℂ) ^ 2 * (n : ℂ)⁻¹ * (n : ℂ)⁻¹ = 1 := by field_simp
  linear_combination (star (D.H c p') * star (D.H p' p) * D.H c p * X p r *
    (D.H c r' * D.H r' r * star (D.H c r))) * ((n : ℂ) ^ 2 * (n : ℂ)⁻¹) * hs +
    (star (D.H c p') * star (D.H p' p) * D.H c p * X p r *
    (D.H c r' * D.H r' r * star (D.H c r))) * e

/-- The entries of `n² Q* X` as bowtie sums. -/
theorem Qs_entry (X : Mat) (p' r' : Fin n) :
    (n : ℂ) ^ 2 * D.Qs X p' r' = ∑ p, ∑ r, ∑ c, X p r * D.qsTie c p p' r r' := by
  simp only [Qs, avg_apply, adjFam, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose, smul_eq_mul, U, triangleSlice,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hs := D.scale_mul_star
  have hn := D.n_ne_zero
  simp only [qsTie, star_mul, star_star]
  have e : (n : ℂ) ^ 2 * (n : ℂ)⁻¹ * (n : ℂ)⁻¹ = 1 := by field_simp
  linear_combination (D.H c p * D.H p p' * star (D.H c p') * X p r *
    (star (D.H c r) * star (D.H r r') * D.H c r')) * ((n : ℂ) ^ 2 * (n : ℂ)⁻¹) * hs +
    (D.H c p * D.H p p' * star (D.H c p') * X p r *
    (star (D.H c r) * star (D.H r r') * D.H c r')) * e

end TriangleData

end SymPlGH.Evaluation.Parity
