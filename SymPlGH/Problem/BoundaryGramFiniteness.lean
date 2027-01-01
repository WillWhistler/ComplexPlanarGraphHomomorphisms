module

public import SymPlGH.Problem.Actual.ActualBoundaryGrams

/-!
# Finite trace-one Grams of ordered graph tensors

Binary ray finiteness bounds the trace-one one-port Grams directly.
For two retained ports the same finite binary frame bounds the
anchored channels of the actual reflected graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom SymPlGH
open scoped Matrix Classical

variable {C : Type} [Fintype C]

/-- Normalized one-port Grams form a finite set when their
reflection witnesses use a palette of finite binary type. -/
theorem finite_normalizedOnePortBoundaryGrams
    (tables : Set (Matrix C C ℂ))
    (conjugate : ∀ A ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, Z = (c : ℂ) • A.map star)
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (grams : Set (Matrix C C ℂ)) (normalized : ∀ R ∈ grams, R.trace = 1)
    (actual : ∀ R ∈ grams, ∃ (b : ℕ) (V E : Type) (_ : Fintype V) (_ : Fintype E)
      (G : MultiGraph (Fin 1 ⊕ (Fin b ⊕ V)) E), Nonempty (SplitBoundaryDrawing G) ∧
      ∃ W : E → Matrix C C ℂ, (∀ e, W e ∈ tables) ∧ ∃ c : ℂ, R = c •
        (Matrix.of fun i j => ∑ z, splitBoundaryArray G W (fun _ => i) z *
          star (splitBoundaryArray G W (fun _ => j) z))) : grams.Finite := by
  apply finite_of_projectiveRays_with_fixed_functional grams _
    (Matrix.traceLinearMap C ℂ (α := ℂ)) 1 one_ne_zero normalized
  apply finite.subset
  rintro ray ⟨R,mem,rfl⟩
  obtain ⟨b,V,E,_,_,G,⟨D⟩,W,labels,c,equal⟩ := actual R mem
  have live : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at equal
    have h := normalized R mem
    rw [equal,Matrix.trace_zero] at h
    exact zero_ne_one h
  have witness := planarBinaryGraphValue_of_boundaryGram G D W labels (starRingEnd ℂ) conjugate
  refine ⟨_,witness,?_⟩
  rw [equal,projectiveRay_smul_nonzero ℂ c live]
  rfl

private theorem exists_scale_factor_gram {I J : Type} [Fintype I] [Fintype J]
    (U : Matrix I J ℂ) (c : ℂ) (normalized : (c • (U * Uᴴ)).trace = 1) :
    ∃ u : ℂ, c = u * star u := by
  let h : ℝ := ∑ i : I, ∑ j : J, Complex.normSq (U i j)
  have trace : (U * Uᴴ).trace = (h : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, h, Complex.ofReal_sum]
  rw [Matrix.trace_smul,smul_eq_mul,trace] at normalized
  have nh : h ≠ 0 := by
    intro zero
    rw [zero,Complex.ofReal_zero,mul_zero] at normalized
    exact zero_ne_one normalized
  have hnonneg : 0 ≤ h :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hp := lt_of_le_of_ne hnonneg nh.symm
  have square : (Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹ = h⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le]
  let u := (Real.sqrt h)⁻¹
  refine ⟨(u : ℂ),?_⟩
  calc
    c = (h : ℂ)⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr nh)).mpr normalized
    _ = (u : ℂ) * star (u : ℂ) := by
      rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
      change (h : ℂ)⁻¹ = (((Real.sqrt h)⁻¹ * (Real.sqrt h)⁻¹ : ℝ) : ℂ)
      rw [square,Complex.ofReal_inv]

/-- Rotated ordered boundaries and complementary-arc reflection
supply the actual presentations for the adjacent channel theorem. -/
theorem finite_normalizedTwoPortBoundaryGrams [DecidableEq C]
    (tables : Set (Matrix C C ℂ))
    (conjugate : ∀ A ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, Z = (c : ℂ) • A.map star)
    (finite : (projectiveRay ℂ '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (grams : Set (Matrix (C × C) (C × C) ℂ)) (normalized : ∀ R ∈ grams, R.trace = 1)
    (actual : ∀ R ∈ grams, ∃ (b : ℕ) (V E : Type) (_ : Fintype V) (_ : Fintype E)
      (G : MultiGraph (Fin 2 ⊕ (Fin b ⊕ V)) E), Nonempty (SplitBoundaryDrawing G) ∧
      ∃ W : E → Matrix C C ℂ, (∀ e, W e ∈ tables) ∧ ∃ c : ℂ,
        R = c • (adjacentBoundaryArray G W * (adjacentBoundaryArray G W)ᴴ)) : grams.Finite := by
  have forward : ∀ A ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, A.map star = (c : ℂ) • Z := by
    intro A hA
    obtain ⟨Z,hZ,c,hc⟩ := conjugate A hA
    refine ⟨Z,hZ,c⁻¹,?_⟩
    rw [hc,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  apply finite_normalizedGraphAdjacentGrams_of_fourPorts tables forward finite grams normalized
  intro R mem
  obtain ⟨b,V,E,_,_,G,⟨D⟩,W,labels,c,equal⟩ := actual R mem
  let U := adjacentBoundaryArray G W
  obtain ⟨u,hu⟩ := exists_scale_factor_gram U c (equal ▸ normalized R mem)
  have live : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at equal
    have h := normalized R mem
    rw [equal,Matrix.trace_zero] at h
    exact zero_ne_one h
  refine ⟨Fin b → C,inferInstance,u • U,?_,?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hu]
    exact equal
  · have witness := planarChoiGraphValue_of_boundaryGram G D W labels conjugate
    obtain ⟨V',E',_,_,H,planar,Z,hZ,scalar,value⟩ := witness
    refine ⟨V',E',inferInstance,inferInstance,H,planar,Z,hZ,Units.mk0 c live * scalar,?_⟩
    have reshuffle : adjacentChoiOperator (c • (U * Uᴴ)) =
        c • adjacentChoiOperator (U * Uᴴ) := by
      ext p q
      rfl
    rw [equal, reshuffle, value, smul_smul, Units.val_mul, Units.val_mk0]

end SymPlGH
