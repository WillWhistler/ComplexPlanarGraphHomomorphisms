module

public import SymPlGH.Problem.ChannelObjectGraphFrame
public import SymPlGH.Problem.Ordered.OrderedChannelRectangle

/-!
# Finite adjacent Grams from actual graph readouts

At one colour sort, the actual one-port Grams furnish finitely many
projected objects. The actual four-port Grams live in the planar
rectangular channel family. Its two readouts therefore bound the
number of normalized adjacent Grams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Matrix Classical ComplexOrder

variable {C : Type} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
private theorem trace_leftGram {Z : Type} [Fintype Z] (U : Matrix (C × C) Z ℂ) :
    (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ).trace = (U * Uᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    adjacentLeftFactor, Matrix.of_apply, Fintype.sum_prod_type]

omit [DecidableEq C] in
private theorem trace_rightGram {Z : Type} [Fintype Z] (U : Matrix (C × C) Z ℂ) :
    (adjacentRightFactor U * (adjacentRightFactor U)ᴴ).trace = (U * Uᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    adjacentRightFactor, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem normalized_marginal_projection {tables : Set (Matrix C C ℂ)}
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (A : Matrix C C ℂ) (actual : PlanarBinaryGraphValue tables A)
    (psd : A.PosSemidef) (traceOne : A.trace = 1) :
    ∃ P : ChannelProjection C, PlanarBinaryGraphValue tables P.matrix ∧
      A = ((P.scale : ℂ)⁻¹ * (P.scale : ℂ)⁻¹) • P.matrix := by
  have live : A ≠ 0 := by
    intro h
    rw [h,Matrix.trace_zero] at traceOne
    exact zero_ne_one traceOne
  obtain ⟨P,hP,m,_,eq⟩ := actual.exists_actualProjection psd live finite
  refine ⟨P,hP,?_⟩
  have trace := congrArg Matrix.trace eq
  rw [traceOne, Matrix.trace_smul, ← P.scale_sq,smul_eq_mul] at trace
  have scalar : (m : ℂ) = (P.scale : ℂ)⁻¹ * (P.scale : ℂ)⁻¹ := by
    rw [← mul_inv_rev, ← one_div]
    exact (eq_div_iff (mul_ne_zero P.scale_ne_zero P.scale_ne_zero)).mpr
      (by simpa only [pow_two] using trace.symm)
  rw [eq,scalar]

/-- Both marginal Grams and the four-port Choi tensor must have
actual graph witnesses. The compositions, adjoints, and two
readouts are then realized within one and the same palette. -/
theorem finite_normalizedGraphAdjacentGrams
    (tables : Set (Matrix C C ℂ))
    (conjugate : ∀ W ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, W.map star = (c : ℂ) • Z)
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (grams : Set (Matrix (C × C) (C × C) ℂ))
    (normalized : ∀ R ∈ grams, R.trace = 1)
    (actual : ∀ R ∈ grams, ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (C × C) Z ℂ),
      R = U * Uᴴ ∧
      PlanarBinaryGraphValue tables (adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ) ∧
      PlanarBinaryGraphValue tables (adjacentRightFactor U * (adjacentRightFactor U)ᴴ) ∧
      PlanarChoiGraphValue tables (adjacentChoiOperator R)) :
    grams.Finite := by
  classical
  let F := RectangularChoiGraphValue.channelFamily tables conjugate finite
  let objects : Set (ChannelProjection C) := {P | PlanarBinaryGraphValue tables P.matrix}
  have objectsFinite : objects.Finite := finite_actualGraphChannelProjections tables finite
  apply F.adjacentGrams_finite () () objects objects objectsFinite objectsFinite grams normalized
  intro R hR
  obtain ⟨Z,_,U,rfl,left,right,channel⟩ := actual R hR
  have trace := normalized _ hR
  obtain ⟨P,actualP,leftEq⟩ := normalized_marginal_projection finite _ left
    (Matrix.posSemidef_self_mul_conjTranspose _) ((trace_leftGram U).trans trace)
  obtain ⟨Q,actualQ,rightEq⟩ := normalized_marginal_projection finite _ right
    (Matrix.posSemidef_self_mul_conjTranspose _) ((trace_rightGram U).trans trace)
  have live := mul_ne_zero P.scale_ne_zero Q.scale_ne_zero
  refine ⟨P.transpose,actualP.transpose,Q,actualQ,_,live,?_⟩
  change ChannelAnchorLaws P.transpose Q _ ∧ RectangularChoiGraphValue tables _
  refine ⟨scaledGramChoi_anchorLaws U P Q leftEq rightEq,?_⟩
  rcases channel.rectangular with ⟨V,E,vf,ef,G,hG,W,hW,c,value⟩
  exact ⟨V,E,vf,ef,G,hG,W,hW,
    Units.mk0 _ live * c,by rw [value,Units.val_mul,Units.val_mk0,smul_smul]⟩

end SymPlGH
