module

public import SymPlGH.Core.AnchoredGramChannels
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Problem.NeutralCodeMapBank

/-!
# Projected channel objects in a neutral marked bank

The same native Gram and its positive powers supply the
projection on its original neutral word. The normalized object
keeps the positive square root of its trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical ComplexOrder

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {input : Fin a → Bool} {output : Fin b → Bool}
  {I J : Type} [Fintype I] [Fintype J]

theorem neutralCodeMapBank_smul
    {sourceChart : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {targetChart : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {A : Matrix J I ℂ} (actual : A ∈ D.neutralCodeMapBank input output sourceChart targetChart)
    (c : ℂ) (live : c ≠ 0) :
    c • A ∈ D.neutralCodeMapBank input output sourceChart targetChart := by
  obtain ⟨G,scale,scaleLive,entry⟩ := actual
  refine ⟨G,scale*c⁻¹,mul_ne_zero scaleLive (inv_ne_zero live),?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_assoc,inv_mul_cancel₀ live,mul_one]
  exact entry

omit [Fintype J] in
private theorem channelObject_eq_of_matrix {U V : ChannelProjection I}
    (same : U.matrix = V.matrix) : U = V := by
  cases U with
  | mk A ah ai a apos aread =>
    cases V with
    | mk B bh bi b bpos bread =>
      change A = B at same
      subst B
      have equal : a = b := by
        apply (pow_left_inj₀ apos.le bpos.le (Nat.succ_ne_zero 1)).mp
        apply Complex.ofReal_injective
        rw [Complex.ofReal_pow,Complex.ofReal_pow,aread,bread]
      subst b
      rfl

omit [Fintype J] in
/-- Each finite ray in the same neutral bank determines at most one
nonzero normalized channel object. -/
theorem finite_neutralChannelObjects (chart : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)
    (finite : (projectiveRay ℂ '' D.neutralCodeMapBank input input chart chart).Finite) :
    {E : ChannelProjection I | E.matrix ∈ D.neutralCodeMapBank input input chart chart}.Finite := by
  apply Set.Finite.of_injOn (f := fun E : ChannelProjection I => projectiveRay ℂ E.matrix)
    (t := projectiveRay ℂ '' D.neutralCodeMapBank input input chart chart) _ _ finite
  · intro E actual
    exact ⟨E.matrix,actual,rfl⟩
  · intro E _ F _ same
    exact channelObject_eq_of_matrix (eq_of_projectiveRay_eq_of_idempotent E.idempotent F.idempotent same)

omit [Fintype J] in
/-- A trace-one reduced Gram in the native bank is the corresponding
normalized projection. Its placed witness is reused at a different
scalar on that same ray. -/
theorem exists_neutralTraceOneGramProjection (chart : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)
    (unit : chartᴴ * chart = 1)
    (finite : (projectiveRay ℂ '' D.neutralCodeMapBank input input chart chart).Finite)
    (A : Matrix I I ℂ) (actual : A ∈ D.neutralCodeMapBank input input chart chart)
    (psd : A.PosSemidef) (traceOne : A.trace = 1) :
    ∃ E : ChannelProjection I, E.matrix ∈ D.neutralCodeMapBank input input chart chart ∧
      A = ((E.scale : ℂ)⁻¹ * (E.scale : ℂ)⁻¹) • E.matrix := by
  have live : A ≠ 0 := by
    intro zero
    rw [zero,Matrix.trace_zero] at traceOne
    exact zero_ne_one traceOne
  have powers (n : ℕ) : A^(n+1) ∈ D.neutralCodeMapBank input input chart chart := by
    induction n with
    | zero => simpa only [Nat.zero_add,pow_one] using actual
    | succ n ih =>
      rw [pow_succ _ (n+1)]
      exact D.neutralCodeMapBank_series unit actual ih
  obtain ⟨mass,positive,E,hermitian,idem,E_live,entry⟩ :=
    exists_projector_of_finite_psd_powerRays A psd live (finite.subset (by
      rintro _ ⟨n,rfl⟩
      exact ⟨_,powers n,rfl⟩))
  have mass_live : (mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have E_actual : E ∈ D.neutralCodeMapBank input input chart chart := by
    have cast := D.neutralCodeMapBank_smul actual (mass : ℂ)⁻¹ (inv_ne_zero mass_live)
    rw [entry,smul_smul,inv_mul_cancel₀ mass_live,one_smul] at cast
    exact cast
  have E_psd : E.PosSemidef := by
    have square : Eᴴ * E = E := by rw [show Eᴴ = E from hermitian,idem.eq]
    exact square ▸ Matrix.posSemidef_conjTranspose_mul_self E
  obtain ⟨nonnegative,imaginaryZero⟩ := Complex.nonneg_iff.mp E_psd.trace_nonneg
  have realPositive : 0 < E.trace.re := by
    apply lt_of_le_of_ne nonnegative
    intro zero
    exact E_live (E_psd.trace_eq_zero_iff.mp (Complex.ext zero.symm imaginaryZero.symm))
  let object : ChannelProjection I :=
    ⟨E,hermitian,idem,Real.sqrt E.trace.re,Real.sqrt_pos.mpr realPositive,by
      rw [← Complex.ofReal_pow,Real.sq_sqrt nonnegative]
      exact Complex.ext rfl imaginaryZero⟩
  refine ⟨object,E_actual,?_⟩
  have massTrace := congrArg Matrix.trace entry
  rw [traceOne,Matrix.trace_smul,← show (object.scale : ℂ)^2 = E.trace from object.scale_sq,
    smul_eq_mul] at massTrace
  have scalar : (mass : ℂ) = (object.scale : ℂ)⁻¹ * (object.scale : ℂ)⁻¹ := by
    rw [← _root_.mul_inv_rev,← one_div]
    exact (eq_div_iff (mul_ne_zero object.scale_ne_zero object.scale_ne_zero)).mpr
      (by simpa only [pow_two] using massTrace.symm)
  simpa only [scalar] using entry

end SymPlGH.TwoSorted.FramedProductData
