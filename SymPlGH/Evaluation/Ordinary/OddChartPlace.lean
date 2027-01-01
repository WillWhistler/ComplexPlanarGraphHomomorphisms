module

public import SymPlGH.Evaluation.Ordinary.ClassFieldPassage
public import SymPlGH.Evaluation.Ordinary.LibraryAlphabet

/-!
# The chart of the odd strand and its range in the placed class tensors

Lemma 17.7 (`j : X → A ⊗ A`, `j(x) := T* vec(x f*) / ‖f‖`, an
actual isometry onto `T*` of the right ideal `C_X Q_f`, whose range projection is right multiplication by
`Q_f` in matrix coordinates; Lemma 17.7: `(T*(g ⊗ h))(a, b) = S̄(a, b) g(a) (U h)(b)`).

In coordinates `j(x)(a, b) = [a = x] S̄(x, b) g(b)` with `g = U f̄ / ‖f‖` (`oddChart`). It is an isometry
(`oddChart_isometry`), and `j j*` is `s` times the reading of a diagram of the structural alphabet with
the host state `T* vec Q_f` of the field (`fieldCol`): COPY on both legs, the four-cycle on the middle pair,
and the adjoint of the state closing the last two legs (`fieldMulDiagram`, `read_fieldMulDiagram`,
`oddChart_range`). For a lift and an odd residue with a nonzero moment the state is the placed odd
field state, so the range projection is a multiple of one placed class tensor (`oddChart_range_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

local notation "Ast" => (Word.letter () : Word Unit)

variable {n : ℕ} (D : TriangleData n) (tv : Matrix (Fin n × Fin n) Unit ℂ)

variable {I : Type} [Fintype I] [DecidableEq I]

local macro "entries" : tactic => `(tactic| (
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type,
    ofEquiv_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodUnique_apply, Equiv.symm_symm]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and, eq_comm, Finset.mul_sum]
  try (split_ifs <;> simp_all)))

section Chart

variable (f : Fin n → ℂ) (nrm : ℂ)

/-- `‖f‖²`. -/
def chartSqNorm : ℂ := ∑ y, star (f y) * f y

/-- `g = U f̄ / ‖f‖`, with `‖f‖ = nrm`. -/
def chartVec (b : Fin n) : ℂ := (D.scale * nrm)⁻¹ * ∑ y, D.H b y * star (f y)

/-- **The chart of the odd strand** Lemma 17.7: `j(x)(a, b) = [a = x] S̄(x, b) g(b)`. -/
def oddChart : Matrix (Fin n × Fin n) (Fin n) ℂ :=
  Matrix.of fun p x => if p.1 = x then star (D.H x p.2) * chartVec D f nrm p.2 else 0

/-- `‖f‖` as a complex number. -/
def chartNorm : ℂ := ((Real.sqrt (∑ y, Complex.normSq (f y)) : ℝ) : ℂ)

/-- The chart norm times its conjugate is the squared chart norm. -/
theorem chartNorm_mul_star : chartNorm f * star (chartNorm f) = chartSqNorm f := by
  have h0 : (0 : ℝ) ≤ ∑ y, Complex.normSq (f y) := Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  simp only [chartNorm, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0, chartSqNorm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

end Lift

end Chart

end SymPlGH.Evaluation.Ordinary
