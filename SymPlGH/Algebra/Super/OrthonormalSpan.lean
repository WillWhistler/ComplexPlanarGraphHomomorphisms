module

public import SymPlGH.Algebra.Super.GoodField
public import SymPlGH.Core.AlgebraicHermitianNormalization

/-!
# Orthonormal bases of spans with entries in a good field

The span of a finite family of vectors with entries in a good field `F` has an orthonormal basis
with entries in `F`: a linearly independent subfamily is orthonormalized by an invertible change of
coordinates over `F` (`exists_algebraicOrthonormalColumns`, the route of
`exists_algebraicRangeChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Conjugation restricted to a good field. -/
def GoodField.conjHom (F : GoodField) : F.K →+* F.K where
  toFun z := ⟨star (z : ℂ), F.star_mem z.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- **An orthonormal basis of a span, with entries in the good field.** -/
theorem exists_orthonormal_span (F : GoodField) (s : Set (ι → ℂ)) (hfin : s.Finite)
    (hs : ∀ v ∈ s, KVec F v) :
    ∃ (k : ℕ) (b : Fin k → ι → ℂ), (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range b) = Submodule.span ℂ s ∧ ∀ i, KVec F (b i) := by
  classical
  obtain ⟨b0, hb0, hspan, hli⟩ := exists_linearIndependent ℂ s
  have b0fin : b0.Finite := hfin.subset hb0
  let _ : Fintype b0 := b0fin.fintype
  let e : F.K →+* ℂ := F.K.subtype
  let A : Matrix ι b0 F.K := fun y v => ⟨(v : ι → ℂ) y, hs v (hb0 v.2) y⟩
  have Amap : A.map e = Matrix.of fun (y : ι) (v : b0) => (v : ι → ℂ) y := rfl
  have mulVecA : ∀ c : b0 → ℂ, (A.map e).mulVec c = ∑ v, c v • (v : ι → ℂ) := by
    intro c; funext y
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Amap,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have independent : Function.Injective (A.map e).mulVec := by
    intro c c' h
    have zero : ∑ v, (c - c') v • (v : ι → ℂ) = 0 := by
      rw [← mulVecA, Matrix.mulVec_sub, h, sub_self]
    have all := (Fintype.linearIndependent_iff.1 hli) (c - c') zero
    funext v; exact sub_eq_zero.1 (all v)
  obtain ⟨T, hT⟩ := SymPlGH.exists_algebraicOrthonormalColumns A e F.conjHom (fun z => rfl) independent
  set J := (A * (T : Matrix b0 b0 F.K)).map e with hJ
  let eqv := Fintype.equivFin b0
  refine ⟨Fintype.card b0, fun i y => J y (eqv.symm i), fun i j => ?_, ?_, fun i y => ?_⟩
  · have := congrFun (congrFun hT (eqv.symm i)) (eqv.symm j)
    rw [Matrix.mul_apply] at this
    simp only [conjTranspose_apply, Matrix.one_apply, eqv.symm_apply_eq, eqv.apply_symm_apply] at this
    rw [dotProduct]
    simp only [Pi.star_apply]
    rw [this]
  · -- the columns of `A T` span the columns of `A`
    have Aback : A.map e = J * ((↑T⁻¹ : Matrix b0 b0 F.K)).map e := by
      rw [hJ, ← Matrix.map_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one]
    have colJ : ∀ i, (fun y => J y (eqv.symm i)) = ∑ v, ((↑T : Matrix b0 b0 F.K) v (eqv.symm i) : ℂ) •
        (v : ι → ℂ) := by
      intro i; funext y
      rw [hJ, Matrix.map_apply, Matrix.mul_apply, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [map_mul, Pi.smul_apply, smul_eq_mul, A, e, Subfield.coe_subtype]
      ring
    have colA : ∀ v : b0, (v : ι → ℂ) = ∑ i, (((↑T⁻¹ : Matrix b0 b0 F.K)) (eqv.symm i) v : ℂ) •
        (fun y => J y (eqv.symm i)) := by
      intro v; funext y
      have := congrFun (congrFun Aback y) v
      rw [Matrix.map_apply, Matrix.mul_apply] at this
      change (v : ι → ℂ) y = _ at this
      rw [this, Finset.sum_apply]
      refine (Fintype.sum_equiv eqv _ _ fun w => ?_)
      simp only [Matrix.map_apply, Pi.smul_apply, smul_eq_mul, eqv.symm_apply_apply]
      exact mul_comm _ _
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (fun y => J y (eqv.symm i)) ∈ _
      rw [colJ i]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span v.2)
    · rw [Submodule.span_le]
      intro v hv
      have := colA ⟨v, hv⟩
      change v = _ at this
      rw [SetLike.mem_coe, this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact ((A * (T : Matrix b0 b0 F.K)) y (eqv.symm i)).2

end SymPlGH.Algebra.Super
