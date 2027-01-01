module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Odd.Fine.CopyCut

/-!
# The flat host at one copy of the reference (Lemma 15.17, Lemma 15.16, Lemma 15.17)

Lemma 15.17, Lemma 15.16, Lemma 15.17.

The flat product of a host of the balanced word category is balanced over the reference: it factors
through the balanced embedding, and the balancing identifies the two middle actions
(`hostFlat_balanced`: `m (r(x) ⊗ 1) = m (1 ⊗ l(x))`). With its left and right linearity
(`hostFlat_left_kron_one`, `hostFlat_one_kron_right`) and the grades being bimodule maps
(`hostFlatProj_left_right`), a self-adjoint idempotent `p` of the reference with coordinates `W` of
`l(p) r(p)` cuts the flat host to its copy at `p`, a graded standard Frobenius algebra once the weight `w` of
the copy is given (`hostFlatCopy`, through `GradedFrobenius.atCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **The flat product is balanced over the reference**: `m (r(x) ⊗ 1) = m (1 ⊗ l(x))`. -/
theorem hostFlat_balanced (x : K) :
    hostFlatMul Hs * (Hs.H.bo.bim.right (op x) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) =
      hostFlatMul Hs * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Hs.H.bo.bim.left x) := by
  unfold hostFlatMul
  rw [← Eb_adj_bal Hs.H.bo Hs.H.bo, Matrix.mul_assoc, Matrix.mul_assoc,
    RefBimodule.balancing_right_eq_left]
  simp only [Matrix.mul_assoc]

end HostFlat

end SymPlGH.Evaluation.Odd.Fine
