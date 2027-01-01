module

public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Core.MixedProbeCableMultiplication

/-!
# A subspace whose compressed passage is unitary is kept by the passage (Lemma 15.16)

Lemma 15.16 (the old
passages restrict to the range `Z_R` of the chart).

For a magic passage `p` (blocks orthogonal projections, rows summing to `1`) and an isometry `J`,
the compressed blocks `C_ab = Jᴴ B_ab J` sum to `1` along a row, and
`C_ab - C_ab² = Xᴴ X` with `X = (1 - J Jᴴ) B_ab J`. If the compressed passage is unitary, the row
sums of `C_ab²` are `1` too, so every `X` vanishes: `B_ab J = J (Jᴴ B_ab J)`, the range of `J` is
kept (`keeps_of_compress_rowSq`, `keeps_of_compress_unitary`), and the carrier restricts (`Carrier.restrict`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped ComplexOrder

variable {Y Z U : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype U] [DecidableEq U]

/-- **A passage keeps the range of an isometry when its compression is a coisometry**: rows of
the compressed blocks have squares summing to `1`. -/
theorem keeps_of_compress_rowSq {p : Matrix (Y × U) (U × Y) ℂ} (h : CheckerboardBlockProjections p)
    (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1)
    (sq : ∀ a, ∑ b, (Jᴴ * passageBlock p a b * J) * (Jᴴ * passageBlock p a b * J) = 1) (a b : U) :
    passageBlock p a b * J = J * (Jᴴ * passageBlock p a b * J) := by
  set X : U → Matrix Y Z ℂ := fun b => (1 - J * Jᴴ) * passageBlock p a b * J with hX
  have herm : ∀ b, (passageBlock p a b)ᴴ = passageBlock p a b := fun b => h.hermitian a b
  have idem : ∀ b, passageBlock p a b * passageBlock p a b = passageBlock p a b := by
    intro b
    have := h.rowProduct a b b
    simpa using this
  have proj : (1 - J * Jᴴ)ᴴ * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ, iso, Matrix.one_mul]
    abel
  have gram : ∀ b, (X b)ᴴ * X b = Jᴴ * passageBlock p a b * J -
      (Jᴴ * passageBlock p a b * J) * (Jᴴ * passageBlock p a b * J) := by
    intro b
    have e : (1 - J * Jᴴ)ᴴ * ((1 - J * Jᴴ) * (passageBlock p a b * J)) =
        (1 - J * Jᴴ) * (passageBlock p a b * J) := by rw [← Matrix.mul_assoc, proj]
    simp only [hX, conjTranspose_mul, herm, Matrix.mul_assoc, e]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc (passageBlock p a b) (passageBlock p a b), idem]
    simp only [Matrix.mul_assoc]
  have total : ∑ b, (X b)ᴴ * X b = 0 := by
    simp only [gram, Finset.sum_sub_distrib, sq a]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.rowSum a, Matrix.mul_one, iso, sub_self]
  have each : ∀ b, X b = 0 := by
    have tr : ∑ b, ((X b)ᴴ * X b).trace = 0 := by
      rw [← Matrix.trace_sum, total, Matrix.trace_zero]
    have nonneg : ∀ b, 0 ≤ ((X b)ᴴ * X b).trace.re :=
      fun b => (RCLike.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self (X b)).trace_nonneg).1
    intro b
    have hre : ∑ c, ((X c)ᴴ * X c).trace.re = 0 := by
      rw [← Complex.re_sum, tr, Complex.zero_re]
    have hb : ((X b)ᴴ * X b).trace.re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => nonneg c)).1 hre b (Finset.mem_univ b)
    apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1
    apply Complex.ext
    · exact hb
    · have hps := (Matrix.posSemidef_conjTranspose_mul_self (X b)).trace_nonneg
      simpa using (Complex.nonneg_iff.1 hps).2.symm
  have hb := each b
  simp only [hX, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hb
  rw [hb]
  simp only [Matrix.mul_assoc]

/-- **A magic passage keeps a subspace whose compressed passage is a coisometry** (Lemma 15.16). -/
theorem keeps_of_compress_unitary {p : Matrix (Y × U) (U × Y) ℂ} (h : CheckerboardBlockProjections p)
    (J : Matrix Y Z ℂ) (iso : Jᴴ * J = 1) (coiso : restrictPass p J * (restrictPass p J)ᴴ = 1)
    (a b : U) : passageBlock p a b * J = J * (Jᴴ * passageBlock p a b * J) := by
  refine keeps_of_compress_rowSq h J iso (fun a => ?_) a b
  have herm : ∀ k j, (passageBlock (restrictPass p J) k j).IsHermitian := by
    intro k j
    rw [passageBlock_restrictPass]
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.hermitian k j,
      Matrix.mul_assoc]
  have := passageBlock_rowResolution (restrictPass p J) coiso herm a a
  simpa [passageBlock_restrictPass] using this

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
