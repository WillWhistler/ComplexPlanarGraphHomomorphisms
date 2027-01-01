module

public import SymPlGH.Evaluation.Odd.Selection.MatchingCut

/-!
# The Gram operator of a grade and the traces of the position moves (Lemma 15.16)

Lemmas 15.16 and 15.17. For a subspace `V`
of matrices and a Parseval frame `b` of `V` (`x = ∑ Tr(b_kᴴ x) b_k` on `V`), the Gram operator
`∑ b_kᴴ b_k` does not depend on the frame (`gram_indep`). The adjoints of a frame of `C_g` are a
frame of `C_{-g}` (`star_frame`), so in a matching cut algebra both `∑ bᴴ b` and `∑ b bᴴ` are the
scalar `s^{-1}` on every grade (`gram_star`). Consequently the move
`θ_g(p) = ∑ x_k p y_k` of Lemma 15.17, built from the split of the unit, keeps traces:
`Tr θ_g(p) = Tr p` (`trace_theta`). This is the trace argument behind the equal block dimension
of Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

section Frames

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Parseval frame of a subspace of matrices for the Hilbert–Schmidt form. -/
def IsParsevalFrame {κ : Type} [Fintype κ] (V : Submodule ℂ (Matrix ι ι ℂ))
    (b : κ → Matrix ι ι ℂ) : Prop :=
  (∀ k, b k ∈ V) ∧ ∀ x ∈ V, x = ∑ k, ((b k)ᴴ * x).trace • b k

omit [DecidableEq ι] in
/-- The Gram operator `∑ bᴴ b` of a Parseval frame depends only on the subspace. -/
theorem gram_indep {κ κ' : Type} [Fintype κ] [Fintype κ'] {V : Submodule ℂ (Matrix ι ι ℂ)}
    {b : κ → Matrix ι ι ℂ} {b' : κ' → Matrix ι ι ℂ} (hb : IsParsevalFrame V b)
    (hb' : IsParsevalFrame V b') :
    ∑ k, (b k)ᴴ * b k = ∑ l, (b' l)ᴴ * b' l := by
  calc ∑ k, (b k)ᴴ * b k = ∑ k, (b k)ᴴ * ∑ l, ((b' l)ᴴ * b k).trace • b' l :=
        Finset.sum_congr rfl fun k _ => congrArg ((b k)ᴴ * ·) (hb'.2 _ (hb.1 k))
    _ = ∑ l, ∑ k, ((b' l)ᴴ * b k).trace • ((b k)ᴴ * b' l) := by
        simp only [Matrix.mul_sum, Matrix.mul_smul]
        exact Finset.sum_comm
    _ = ∑ l, (∑ k, ((b k)ᴴ * b' l).trace • b k)ᴴ * b' l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, ← Matrix.trace_conjTranspose,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = ∑ l, (b' l)ᴴ * b' l :=
        Finset.sum_congr rfl fun l _ => by rw [← hb.2 _ (hb'.1 l)]

end Frames

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The frame of each grade is a Parseval frame. -/
theorem frame_isParseval (g : A.G) : IsParsevalFrame (A.part g) (A.frame g).b :=
  ⟨(A.frame g).mem, (A.frame g).parseval⟩

/-- The adjoints of the frame of `C_g` are a Parseval frame of `C_{-g}`. -/
theorem star_frame (g : A.G) : IsParsevalFrame (A.part (-g)) (fun k => ((A.frame g).b k)ᴴ) := by
  refine ⟨fun k => A.star_mem ((A.frame g).mem k), fun x hx => ?_⟩
  have hx' : xᴴ ∈ A.part g := by
    have := A.star_mem hx
    rwa [neg_neg] at this
  have e := congrArg Matrix.conjTranspose ((A.frame g).parseval _ hx')
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at e
  refine e.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm, Matrix.conjTranspose_conjTranspose]

/-- The frames of the grades (Lemma 15.16): `∑ b bᴴ = s^{-1}` over the frame of every grade. -/
theorem gram_star (g : A.G) :
    ∑ k, (A.frame g).b k * ((A.frame g).b k)ᴴ = (A.gramScalar : ℂ) • (1 : Matrix A.ι A.ι ℂ) := by
  have h := gram_indep (A.star_frame g) (A.frame_isParseval (-g))
  simp only [Matrix.conjTranspose_conjTranspose] at h
  rw [h, (A.frame (-g)).gram]

/-- **(Lemma 15.17), trace argument.** The move `θ_g(p) = ∑ x_k p y_k` keeps traces. -/
theorem trace_theta (g : A.G) (p : Matrix A.ι A.ι ℂ) :
    ((A.split g).theta p).trace = p.trace := by
  have hs : (A.gramScalar : ℂ) ≠ 0 := by exact_mod_cast A.gramScalar_pos.ne'
  change (∑ k, ((A.gramScalar : ℂ)⁻¹ • ((A.frame (-g)).b k)ᴴ) * p * (A.frame (-g)).b k).trace = _
  simp only [Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
  rw [← Finset.smul_sum]
  have e : ∑ k, (((A.frame (-g)).b k)ᴴ * p * (A.frame (-g)).b k).trace =
      (p * ∑ k, (A.frame (-g)).b k * ((A.frame (-g)).b k)ᴴ).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e, A.gram_star, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
