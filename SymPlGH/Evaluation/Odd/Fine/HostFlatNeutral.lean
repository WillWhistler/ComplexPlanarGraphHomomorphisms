module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut

/-!
# Central elements of the flat host are neutral; the reference pairing is the trace
(Lemma 15.17)

See Lemma 15.17.

The images `l(x) η = r(x) η` of the reference lie in the flat host, with left multiplication `l(x)` and right
multiplication `r(x)` (`hostFlat_mulLeft`, `hostFlat_mulRight`, `hostFlat_left_eq_right`). So a vector `v` whose left
multiplication commutes with `l(x)` has `r(x) v = v · (l(x) η) = l(x) v` (`hostFlat_neutral_of_comm`), and a map
whose values all commute so is neutral, `l(x) Z = r(x) Z` (`hostFlat_neutral_map`): the input `hneutral` of
`copy_count`.

The pairing of the unit of the reference with `x` is the trace of the normalization, `⟨1, x 1⟩ = τ(x)`
(`refOne_inner_left`). With `∑ b_i² = 1` and `b` orthonormal, `τ` is the trace of the left regular action, so on a
block `M_n` of the reference it is `n Tr`: `τ(p) = n²` for the unit of the block, and `τ(p) = 1` for a point of a
commutative reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Reference

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- **The pairing of the unit of the reference with `x` is `τ(x)`.** -/
theorem refOne_inner_left (x : K) :
    ((refOne F)ᴴ * ((unitObj F).bim.left x * refOne F)) () () = F.τ x := by
  rw [FlatFrobeniusData.left_refOne]
  simp only [refOne, refCoords, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hs : ∀ i, star (F.τ (F.b i)) = F.τ (F.b i) := fun i => by rw [← F.trace_star, F.sa]
  simp only [hs]
  conv_rhs => rw [← F.expand x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

end Reference

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- **A vector commuting with the image of `x` is neutral at `x`**: `r(x) v = l(x) v`. -/
theorem hostFlat_neutral_of_comm (laws : Hs.FrobeniusLaws) (x : K) (v : Matrix Hs.H.bo.bim.ι Unit ℂ)
    (hc : frobeniusLeftAction (hostFlatMul Hs) v * Hs.H.bo.bim.left x =
      Hs.H.bo.bim.left x * frobeniusLeftAction (hostFlatMul Hs) v) :
    Hs.H.bo.bim.right (op x) * v = Hs.H.bo.bim.left x * v := by
  have lw := hostFlat_laws Hs laws
  have hr := hostFlat_mulRight Hs laws x
  rw [← frobRight_eq_mul_insertRightUnit] at hr
  calc Hs.H.bo.bim.right (op x) * v
      = frobRight (hostFlatMul Hs) (Hs.H.bo.bim.right (op x) * hostFlatUnit Hs) * v := by rw [hr]
    _ = frobeniusLeftAction (hostFlatMul Hs) v * (Hs.H.bo.bim.left x * hostFlatUnit Hs) := by
        rw [← leftAction_mul_eq_frobRight_mul, hostFlat_left_eq_right Hs laws x]
    _ = Hs.H.bo.bim.left x * (frobeniusLeftAction (hostFlatMul Hs) v * hostFlatUnit Hs) := by
        rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    _ = Hs.H.bo.bim.left x * v := by rw [leftAction_unit lw]

/-- **A map whose values commute with the image of `x` is neutral at `x`**: `l(x) Z = r(x) Z`. -/
theorem hostFlat_neutral_map (laws : Hs.FrobeniusLaws) (x : K) (Zm : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)
    (hc : ∀ w : Matrix Hs.H.bo.bim.ι Unit ℂ, frobeniusLeftAction (hostFlatMul Hs) (Zm * w) * Hs.H.bo.bim.left x =
      Hs.H.bo.bim.left x * frobeniusLeftAction (hostFlatMul Hs) (Zm * w)) :
    Hs.H.bo.bim.left x * Zm = Hs.H.bo.bim.right (op x) * Zm := by
  ext i j
  have e := hostFlat_neutral_of_comm Hs laws x (Zm * Matrix.single j () 1) (hc _)
  have e2 := congrArg (fun M : Matrix Hs.H.bo.bim.ι Unit ℂ => M i ()) e
  simp only [← Matrix.mul_assoc, Matrix.mul_single_apply_same, mul_one] at e2
  exact e2.symm

end HostFlat

end SymPlGH.Evaluation.Odd.Fine
