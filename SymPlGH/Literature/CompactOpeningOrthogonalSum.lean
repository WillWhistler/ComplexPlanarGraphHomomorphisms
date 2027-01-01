module

public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import SymPlGH.Literature.CompactOpeningExpectState

/-!
# Orthogonalizing finite scalar-simple sums

An inclusion of a scalar-simple summand has positive scalar adjoint
square. Normalize it and project the other inclusions off its range.
This preserves the finite direct sum and every previously orthogonal
summand.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory
open scoped Classical

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

namespace ScalarSimple

/-- At a scalar-simple source, a nonzero arrow has strictly positive real adjoint-square scalar. -/
theorem square_eq_positive_scalar {A X : C} (h : ScalarSimple A) (τ : d.RowState A)
    (f : A ⟶ X) (live : f ≠ 0) : ∃ r : ℝ, 0 < r ∧ f ≫ d.adjoint f = (r : ℂ) • 𝟙 A := by
  obtain ⟨c, hc⟩ := h.scalar (f ≫ d.adjoint f)
  have cSelf : c = star c := by
    apply smul_left_injective ℂ h.id_ne_zero
    have adj := congrArg (fun a : A ⟶ A => d.adjoint a) hc
    rwa [d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ, starRingEnd_apply, d.adjoint_id, hc] at adj
  have cReal : c.im = 0 := by
    have eq := congrArg Complex.im cSelf
    rw [Complex.star_def, Complex.conj_im] at eq
    linarith
  have τOne := τ.square_re_pos (𝟙 A) h.id_ne_zero
  rw [d.adjoint_id, Category.id_comp] at τOne
  have cPos := τ.square_re_pos f live
  rw [hc, map_smul, smul_eq_mul, Complex.mul_re, cReal, zero_mul, sub_zero] at cPos
  refine ⟨c.re, ?_, ?_⟩
  · by_contra! hn
    exact cPos.not_ge (mul_nonpos_of_nonpos_of_nonneg hn τOne.le)
  · rw [hc, show (c.re : ℂ) = c from Complex.ext rfl (by simpa only [Complex.ofReal_im] using cReal.symm)]

/-- A nonzero arrow from a scalar-simple source has an isometric scalar multiple. -/
theorem exists_isometricMultiple {A X : C} (h : ScalarSimple A) (τ : d.RowState A)
    (f : A ⟶ X) (live : f ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ (c • f) ≫ d.adjoint (c • f) = 𝟙 A := by
  obtain ⟨r, hr, eq⟩ := h.square_eq_positive_scalar τ f live
  let a : ℂ := (Real.sqrt r : ℝ)
  have aNe : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne'
  have aSq : a * a = (r : ℂ) := by
    dsimp only [a]
    exact_mod_cast Real.mul_self_sqrt hr.le
  let c := a⁻¹
  refine ⟨c, inv_ne_zero aNe, ?_⟩
  have cSelf : star c = c := by simp [c, a]
  rw [map_smulₛₗ, starRingEnd_apply, cSelf, Linear.smul_comp, Linear.comp_smul, eq, smul_smul, smul_smul]
  have one : c * (c * (r : ℂ)) = 1 := by
    rw [← aSq]
    change a⁻¹ * (a⁻¹ * (a * a)) = 1
    rw [← mul_assoc a⁻¹ a a, inv_mul_cancel₀ aNe, one_mul, inv_mul_cancel₀ aNe]
  rw [mul_assoc, one, one_smul]

end ScalarSimple

namespace FiniteDecomposition

variable {I : Type w} {L : I → C} {X : C} {n : ℕ}

private theorem exists_orthogonalAt (D : FiniteDecomposition L X n) (simple : ∀ k, ScalarSimple (L k))
    (rows : ∀ A : C, d.RowState A) (i : Fin n) : ∃ E : FiniteDecomposition L X n,
      E.label = D.label ∧ E.out i = d.adjoint (E.into i) ∧
        ∀ j, D.out j = d.adjoint (D.into j) → E.out j = d.adjoint (E.into j) := by
  have live : D.into i ≠ 0 := by
    intro hz
    have eq := D.diagonal i
    rw [hz, Limits.zero_comp] at eq
    exact (simple (D.label i)).id_ne_zero eq.symm
  obtain ⟨c, cNe, hIso⟩ := (simple (D.label i)).exists_isometricMultiple (rows _) (D.into i) live
  let v := c • D.into i
  let p := d.adjoint v
  let q : X ⟶ X := 𝟙 X - p ≫ v
  change v ≫ p = 𝟙 (L (D.label i)) at hIso
  have vq : v ≫ q = 0 := by
    dsimp only [q]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hIso, Category.id_comp, sub_self]
  have eiq : D.into i ≫ q = 0 := by
    have h : c • (D.into i ≫ q) = 0 := by simpa only [v, Linear.smul_comp] using vq
    exact (smul_eq_zero.mp h).resolve_left cNe
  have qp : q ≫ p = 0 := by
    dsimp only [q]
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hIso, Category.comp_id, sub_self]
  have vo (j : Fin n) (hij : i ≠ j) : v ≫ D.out j = 0 := by
    dsimp only [v]
    rw [Linear.smul_comp, D.offDiagonal _ _ hij, smul_zero]
  have qo (j : Fin n) (hij : i ≠ j) : q ≫ D.out j = D.out j := by
    dsimp only [q]
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, vo j hij, Limits.comp_zero, sub_zero]
  let into := Function.update (fun j : Fin n => D.into j ≫ q) i v
  let out := Function.update D.out i p
  have into_i : into i = v := Function.update_self _ _ _
  have out_i : out i = p := Function.update_self _ _ _
  have into_other (j : Fin n) (h : j ≠ i) : into j = D.into j ≫ q := Function.update_of_ne h _ _
  have out_other (j : Fin n) (h : j ≠ i) : out j = D.out j := Function.update_of_ne h _ _
  let E : FiniteDecomposition L X n :=
    { label := D.label
      into := into
      out := out
      diagonal := fun j => by
        by_cases hj : j = i
        · subst j
          rw [into_i, out_i, hIso]
        · rw [into_other j hj, out_other j hj, Category.assoc, qo j (Ne.symm hj), D.diagonal]
      offDiagonal := fun j k h => by
        by_cases hj : j = i
        · subst j
          rw [into_i, out_other k h.symm, vo k h]
        · by_cases hk : k = i
          · subst k
            rw [into_other j hj, out_i, Category.assoc, qp, Limits.comp_zero]
          · rw [into_other j hj, out_other k hk, Category.assoc, qo k (Ne.symm hk), D.offDiagonal _ _ h]
      total := by
        have rest : ∑ j ∈ Finset.univ.erase i, D.out j ≫ D.into j = 𝟙 X - D.out i ≫ D.into i :=
          eq_sub_of_add_eq ((Finset.sum_erase_add Finset.univ (fun j => D.out j ≫ D.into j)
            (Finset.mem_univ i)).trans D.total)
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), out_i, into_i]
        calc
          _ = (∑ j ∈ Finset.univ.erase i, D.out j ≫ D.into j ≫ q) + p ≫ v := by
                first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
                apply Finset.sum_congr rfl
                intro j hj
                rw [out_other j (Finset.ne_of_mem_erase hj), into_other j (Finset.ne_of_mem_erase hj)]
          _ = (𝟙 X - D.out i ≫ D.into i) ≫ q + p ≫ v := by
                simp only [← Category.assoc, ← Preadditive.sum_comp, rest]
          _ = _ := by
                rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, eiq, Limits.comp_zero, sub_zero]
                exact sub_add_cancel _ _ }
  have fixed : E.out i = d.adjoint (E.into i) := by
    change out i = d.adjoint (into i)
    rw [out_i, into_i]
  refine ⟨E, rfl, fixed, fun j before => ?_⟩
  by_cases eq : j = i
  · subst j
    exact fixed
  · change out j = d.adjoint (into j)
    have jp : D.into j ≫ p = 0 := by
      have adj := congrArg (fun a => d.adjoint a) (vo j (Ne.symm eq))
      rwa [before, d.adjoint_comp, d.adjoint_adjoint, map_zero] at adj
    rw [out_other j eq, into_other j eq]
    dsimp only [q]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, jp, Limits.zero_comp, sub_zero, before]

/-- Every finite sum of scalar-simple objects has an orthogonal decomposition with the same labels. -/
theorem exists_orthogonal (D : FiniteDecomposition L X n) (simple : ∀ k, ScalarSimple (L k))
    (rows : ∀ A : C, d.RowState A) : ∃ E : FiniteDecomposition L X n,
      E.label = D.label ∧ ∀ j, E.out j = d.adjoint (E.into j) := by
  have process (fixed : Finset (Fin n)) : ∃ E : FiniteDecomposition L X n,
      E.label = D.label ∧ ∀ j ∈ fixed, E.out j = d.adjoint (E.into j) := by
    induction fixed using Finset.induction_on with
    | empty => exact ⟨D, rfl, by simp⟩
    | insert j _ _ ih =>
      obtain ⟨E, labels, already⟩ := ih
      obtain ⟨O, labels', fixed, stable⟩ := E.exists_orthogonalAt simple rows j
      refine ⟨O, labels'.trans labels, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact fixed
      · exact stable k (already k h)
  obtain ⟨E, labels, orthogonal⟩ := process Finset.univ
  exact ⟨E, labels, fun j => orthogonal j (Finset.mem_univ j)⟩

end FiniteDecomposition

end SymPlGH.CompactOpening
