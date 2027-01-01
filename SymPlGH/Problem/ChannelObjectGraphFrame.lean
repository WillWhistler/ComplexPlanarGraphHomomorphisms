module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Core.AnchoredGramChannels
public import SymPlGH.Core.OnePortGramProjection
public import Mathlib.Analysis.Complex.Order

/-!
# Projected objects of the actual binary graph palette

Series gluing realizes every positive power of a nonzero Gram.
A finite binary frame forces its positive eigenvalues to agree,
and determines the corresponding projection and positive anchor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Matrix ComplexOrder Classical

variable {C : Type} [Fintype C] [DecidableEq C]

private def projectionWithPositiveScale (P : Matrix C C ℂ)
    (h : P.IsHermitian) (idem : IsIdempotentElem P) (live : P ≠ 0) :
    ChannelProjection C := by
  have psd : P.PosSemidef := by
    have eq : Pᴴ * P = P := by rw [show Pᴴ = P from h,idem.eq]
    exact eq ▸ Matrix.posSemidef_conjTranspose_mul_self P
  obtain ⟨realNonnegative,imaginaryZero⟩ := Complex.nonneg_iff.mp psd.trace_nonneg
  have realPositive : 0 < P.trace.re := by
    apply lt_of_le_of_ne realNonnegative
    intro zero
    exact live (psd.trace_eq_zero_iff.mp (Complex.ext zero.symm imaginaryZero.symm))
  refine ⟨P,h,idem,Real.sqrt P.trace.re,Real.sqrt_pos.mpr realPositive,?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt realNonnegative]
  exact Complex.ext rfl imaginaryZero

omit [DecidableEq C] in
private theorem projection_matrix_injective : Function.Injective
    (ChannelProjection.matrix : ChannelProjection C → Matrix C C ℂ) := by
  rintro ⟨P,ph,pi,a,apos,aSq⟩ ⟨Q,qh,qi,b,bpos,bSq⟩ (eq : P = Q)
  subst Q
  have scale : a = b := by
    apply (pow_left_inj₀ apos.le bpos.le (by decide : (2 : ℕ) ≠ 0)).mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow, aSq,bSq]
  subst b
  rfl

/-- The finite binary frame contains finitely many normalized
projected objects, with the actual graph realization retained. -/
theorem finite_actualGraphChannelProjections (tables : Set (Matrix C C ℂ))
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    {P : ChannelProjection C | PlanarBinaryGraphValue tables P.matrix}.Finite := by
  apply Set.Finite.of_injOn (f := fun P : ChannelProjection C => projectiveRay ℂ P.matrix)
    (t := projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}) _ _ finite
  · exact fun P h => ⟨P.matrix,h,rfl⟩
  · intro P _ Q _ eq
    exact projection_matrix_injective (eq_of_projectiveRay_eq_of_idempotent P.idempotent Q.idempotent eq)

/-- Any nonzero Gram in the exact graph language is a positive
multiple of a projection with its own actual graph realization. -/
theorem PlanarBinaryGraphValue.exists_actualProjection
    {tables : Set (Matrix C C ℂ)} {A : Matrix C C ℂ}
    (actual : PlanarBinaryGraphValue tables A) (psd : A.PosSemidef) (live : A ≠ 0)
    (finite : (projectiveRay ℂ '' {M | PlanarBinaryGraphValue tables M}).Finite) :
    ∃ P : ChannelProjection C, PlanarBinaryGraphValue tables P.matrix ∧
      ∃ m : ℝ, 0 < m ∧ A = (m : ℂ) • P.matrix := by
  have powers (n : ℕ) : PlanarBinaryGraphValue tables (A ^ (n+1)) := by
    induction n with
    | zero => simpa only [zero_add,pow_one] using actual
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul actual
  have finitePowers : (Set.range (fun n : ℕ => projectiveRay ℂ (A ^ (n+1)))).Finite :=
    finite.subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,powers n,rfl⟩)
  obtain ⟨m,positive,P,h,idem,nonzero,eq⟩ := exists_projector_of_finite_psd_powerRays A psd live finitePowers
  let object := projectionWithPositiveScale P h idem nonzero
  have value : PlanarBinaryGraphValue tables P := by
    let unit := Units.mk0 (m : ℂ) (Complex.ofReal_ne_zero.mpr positive.ne')
    rcases actual with ⟨V,E,_,_,G,drawing,W,hW,c,value⟩
    refine ⟨V,E,inferInstance,inferInstance,G,drawing,W,hW,unit⁻¹*c,?_⟩
    rw [eq] at value
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, unit, Units.val_mk0]
    rw [← smul_smul, ← value, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr positive.ne'), one_smul]
  exact ⟨object,value,m,positive,eq⟩

end SymPlGH
