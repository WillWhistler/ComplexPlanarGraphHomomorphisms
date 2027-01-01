module

public import SymPlGH.Evaluation.Ordinary.ClassOddExtras

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lines overlapping the reference field pass the code

See Section 17. With the presentation `j` of the reference odd field `W(r₀)`, the range projection `j j*` is
the host product with the field state (`oddIso_range`), so the code passes it
(`range_codePasses`). The presentation of the field state of a residue `r` is a multiple of `W(r)`:
`j* g_r = ⟨φ, V_r⟩ W(r)` (`oddIso_adj_fieldG`). So whenever the moments of `r` and `r₀` overlap,
`Σ_x W_x(r₀) conj W_x(r) ≠ 0`, the odd line of `r` is a multiple of `j j* g_r`, a composite of
field states and the host product, and the code passes it literally: its code charge is trivial
(`lineOdd_codePasses_of_overlap`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The host state of the presentation of the reference field is a multiple of its field state. -/
theorem fieldState_liftPhi (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (x : Fin L.order × Fin L.order) :
    fieldState (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀) x =
      ((Real.sqrt L.order : ℂ) * c₀ * star c₀)⁻¹ * fieldG L r₀ x := by
  obtain ⟨x₁, x₂⟩ := x
  have hs := sqrt_order_mul L
  have hs0 := sqrt_order_ne_zero L
  have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have inner : ∑ c, L.core x₁ c * star (fieldV L r₀ c) = L.order * liftMoment L x₁ r₀ := by
    simp only [fieldV, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ y, ∑ c, L.core x₁ c * (star (L.core c y) * liftMoment L y r₀) =
        liftMoment L y r₀ * ∑ c, L.core x₁ c * star (L.core y c) := fun y => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [lift_core_symm L c y]
      ring
    simp only [e, core_rows, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  simp only [fieldState, fieldG, liftPhi_eq, star_mul', star_inv₀, hsr]
  change star (L.core x₁ x₂) * (∑ c, ((Real.sqrt L.order : ℂ))⁻¹ * L.core x₁ c *
      ((star c₀)⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * star (fieldV L r₀ c))) *
      (c₀⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * fieldV L r₀ x₂) = _
  have e2 : ∑ c, ((Real.sqrt L.order : ℂ))⁻¹ * L.core x₁ c *
      ((star c₀)⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * star (fieldV L r₀ c)) =
      ((Real.sqrt L.order : ℂ) * (Real.sqrt L.order : ℂ) * star c₀)⁻¹ *
        ∑ c, L.core x₁ c * star (fieldV L r₀ c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp
  rw [e2, inner, hs]
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hcs : star c₀ ≠ 0 := star_ne_zero.mpr hc₀
  unfold fieldV
  field_simp


/-- The range projection of `j` as a composite: the field state beside the input, then the host
product. -/
theorem oddRange_eq {n : ℕ} (D : TriangleData n) {φ : Fin n → ℂ} (hφ : ∑ b, star (φ b) * φ b = 1) :
    oddIso D φ * (oddIso D φ)ᴴ = D.scale • (hostMul D *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          (Matrix.of fun x (_ : Unit) => fieldState D φ x)) *
        (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ)) := by
  rw [oddIso_range D hφ, ofEquiv_adj]
  have hA : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
      (Matrix.of fun x (_ : Unit) => fieldState D φ x)) *
        ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit).symm =
      Matrix.of fun q p => ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        (Matrix.of fun x (_ : Unit) => fieldState D φ x)) q (p, ()) := by
    ext q p
    exact mul_ofEquiv_apply' _ _ _ _
  rw [hA]
  ext o p
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Fintype.sum_prod_type (f := fun y : Fin n × Fin n => hostMul D o (p, y) * fieldState D φ y),
    Fintype.sum_prod_type (f := fun x : (Fin n × Fin n) × (Fin n × Fin n) =>
      if x.1 = p then hostMul D o x * fieldState D φ x.2 else 0)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The field state of residue `r` as a multiple of its normalisation. -/
theorem fieldG_eq_smul {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    (Matrix.of fun z (_ : Unit) => fieldG L r z) =
      ((Real.sqrt L.order : ℂ) * momentNorm L r) • Matrix.of fun z (_ : Unit) => fieldT L r z := by
  ext z u
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, fieldT]
  rw [← mul_assoc, mul_inv_cancel₀ (fieldScale_ne_zero L hW), one_mul]

end SymPlGH.Evaluation.Ordinary
