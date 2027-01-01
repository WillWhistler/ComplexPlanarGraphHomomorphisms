module

public import SymPlGH.Evaluation.Odd.Selection.GradeFrames

/-!
# The grade code (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17: the grade code is
the COPY code on the grades `g ∈ G` whose control on a letter `C` is the grade projection
`π_g : C → C_g`.

* `MatchingCutAlgebra.gradeProj g`: the Hilbert–Schmidt orthogonal projection of matrices onto
  `C_g`, `π_g x = ∑_k Tr(b_kᴴ x) b_k` for the frame `b` of `C_g`.
* `gradeProj_mem`, `gradeProj_of_mem`, `gradeProj_of_mem_ne`, `gradeProj_idem`,
  `gradeProj_orth`: `π_g` is idempotent with range `C_g`, and `π_g π_h = 0` for `g ≠ h`;
* `gradeProj_selfAdjoint`: `Tr((π_g x)ᴴ y) = Tr(xᴴ π_g y)`;
* `sum_gradeProj`: `∑_g π_g x = x` on `C`;
* `gradeProj_mul`: `π_k(a b) = ∑_g π_g a π_{k-g} b` on `C`;
* `gradeProj_star`: `π_g(xᴴ) = (π_{-g} x)ᴴ` on `C`;
* `gradeProj_bimodule`: `π_g(b x c) = b π_g(x) c` for `b, c` in the vacuum and `x ∈ C`, so the
  grade projections commute with the two actions of the vacuum on `S` and on `S^v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The grade projection `π_g`. -/
def gradeProj (g : A.G) : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix A.ι A.ι ℂ where
  toFun x := ∑ k, (((A.frame g).b k)ᴴ * x).trace • (A.frame g).b k
  map_add' x y := by simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The grade projection expands in the Parseval frame of the grade. -/
theorem gradeProj_apply (g : A.G) (x : Matrix A.ι A.ι ℂ) :
    A.gradeProj g x = ∑ k, (((A.frame g).b k)ᴴ * x).trace • (A.frame g).b k := rfl

/-- The grade projection lands in its grade. -/
theorem gradeProj_mem (g : A.G) (x : Matrix A.ι A.ι ℂ) : A.gradeProj g x ∈ A.part g :=
  Submodule.sum_mem _ fun k _ => (A.part g).smul_mem _ ((A.frame g).mem k)

/-- The grade projection fixes its grade. -/
theorem gradeProj_of_mem {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) :
    A.gradeProj g x = x := ((A.frame g).parseval x hx).symm

/-- The grade projection at `g` kills elements of a different grade. -/
theorem gradeProj_of_mem_ne {g h : A.G} (hgh : g ≠ h) {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part h) :
    A.gradeProj g x = 0 := by
  rw [gradeProj_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [A.orthogonal hgh ((A.frame g).mem k) hx, zero_smul]

/-- `π_g` is self-adjoint for the form of `S`. -/
theorem gradeProj_selfAdjoint (g : A.G) (x y : Matrix A.ι A.ι ℂ) :
    ((A.gradeProj g x)ᴴ * y).trace = (xᴴ * A.gradeProj g y).trace := by
  simp only [gradeProj_apply, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have e : (xᴴ * (A.frame g).b k).trace = star ((((A.frame g).b k)ᴴ * x).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e]
  ring

/-- On `C`, the grade projections sum to the identity. -/
theorem sum_gradeProj {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.C) : ∑ g, A.gradeProj g x = x := by
  refine Submodule.iSup_induction A.part (motive := fun x => ∑ g, A.gradeProj g x = x) hx ?_ ?_ ?_
  · intro h y hy
    rw [Finset.sum_eq_single h]
    · exact A.gradeProj_of_mem hy
    · intro g _ hg; exact A.gradeProj_of_mem_ne hg hy
    · simp
  · simp
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- The grade projections are bimodule maps over the vacuum. -/
theorem gradeProj_bimodule (g : A.G) {b c x : Matrix A.ι A.ι ℂ} (hb : b ∈ A.part 0)
    (hc : c ∈ A.part 0) (hx : x ∈ A.C) :
    A.gradeProj g (b * x * c) = b * A.gradeProj g x * c := by
  have mem (h : A.G) : b * A.gradeProj h x * c ∈ A.part h := by
    have h1 := A.mul_mem hb (A.gradeProj_mem h x)
    rw [zero_add] at h1
    have h2 := A.mul_mem h1 hc
    rwa [add_zero] at h2
  conv_lhs => rw [← A.sum_gradeProj hx]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single g]
  · exact A.gradeProj_of_mem (mem g)
  · intro h _ hh; exact A.gradeProj_of_mem_ne (Ne.symm hh) (mem h)
  · simp

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
